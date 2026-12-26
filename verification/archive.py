# SPDX-License-Identifier: Apache-2.0
"""Assemble two deterministic archives and check them from a fresh extraction."""
from pathlib import Path, PurePosixPath
from zipfile import ZipFile, ZipInfo, ZIP_STORED, BadZipFile
from io import BytesIO
from hashlib import sha256
import argparse,sys
BASE=Path(__file__).resolve().parent
sys.path.insert(0,str(BASE))
from offline import tree
from proof import source_gate
from typeset import SOURCES

COMMON={"LICENSE","NOTICE","VERIFIED.md"}
PROOF={".gitattributes","README.md","PROOF_MAP.md","THEOREM.lock.md","Minimum-sensitivity.pdf"}
CHECKS={"anchors.py","archive.py","construct.py","evidence.py","fidelity.py","kernels.py","offline.py",
        "prepare.py","proof.py","sources.py","stream.py","typeset.py","verify.py","requirements.txt",
        "KernelDiff.lean","Statements.lean","Trace.lean","export/Main.lean","export/lakefile.toml",
        "export/lean-toolchain","export/lake-manifest.json"}
OUTPUT=["hamming-theorem.zip","hamming-verification.zip","SHA256SUMS"]
STAMP=(2026,1,1,0,0,0)

def require(ok,msg):
    if not ok: raise ValueError(msg)

def groups(root):
    source_gate(root/"lean")
    lean={"lean/"+k for k in tree(root/"lean")}
    return [COMMON|PROOF|lean|{"paper/"+k for k in SOURCES},COMMON|{"verification/"+k for k in CHECKS}]

def payload(root):
    a,b=groups(root)
    return {name:(root/name).read_bytes() for name in sorted(a|b)}

def encode(records):
    buf=BytesIO()
    with ZipFile(buf,"w",compression=ZIP_STORED,allowZip64=False) as z:
        for name in sorted(records):
            item=ZipInfo(name,STAMP)
            item.create_system=3
            item.external_attr=0o100644<<16
            z.writestr(item,records[name])
    return buf.getvalue()

def sums(items):
    return "".join(sha256(items[k]).hexdigest()+"  "+k+"\n" for k in sorted(items)).encode()

def make(root):
    body=payload(root)
    updates={z:encode({k:body[k] for k in subset}) for z,subset in zip(OUTPUT[:2],groups(root),strict=True)}
    updates[OUTPUT[-1]]=sums(body|updates)
    return updates

def readzip(data,expected=None):
    with ZipFile(BytesIO(data)) as z:
        names=z.namelist()
        require(not z.comment and names==sorted(set(names)) and
                len(set(n.casefold() for n in names))==len(names),"invalid entry list")
        if expected is not None:require(set(names)==expected,"different archive contents")
        out={}
        for f in z.infolist():
            name=f.filename
            path=PurePosixPath(name)
            require(path.parts and name==path.as_posix() and not path.is_absolute() and
                    "\\" not in name and ":" not in name and ".." not in path.parts and
                    not any(part.startswith(".") and part!=".gitattributes" for part in path.parts),
                    "invalid archive path")
            require(f.create_system==3 and f.compress_type==ZIP_STORED and f.external_attr==0o100644<<16
                    and f.date_time==STAMP and f.flag_bits==0 and not f.extra and not f.comment
                    and f.file_size<16_000_000,"unexpected metadata")
            out[name]=z.read(f)
        require(encode(out)==data,"noncanonical archive")
        return out

def extract(d,raws,expected=(None,None)):
    d.mkdir(parents=True)
    previous={}
    for z,subset in zip(OUTPUT[:2],expected,strict=True):
        for k,data in readzip(raws[z],subset).items():
            if k in previous:
                require(k in COMMON and data==previous[k],"conflicting overlap")
                continue
            path=d/k
            path.parent.mkdir(parents=True,exist_ok=True)
            with path.open("xb") as fp:fp.write(data)
            previous[k]=data
    return previous

def rebuild(source,dest):
    expected=groups(source)
    files=set(tree(source))
    require(files==set.union(*expected)|set(OUTPUT),"unexpected release paths")
    raw={s:(source/s).read_bytes() for s in OUTPUT}
    given=extract(dest,raw,expected)
    require(given==payload(source),"different files in ZIPs")
    rebuilt=make(dest)
    require(rebuilt==raw,"different archive or checksum bytes")
    for name,data in rebuilt.items():
        with (dest/name).open("xb") as fp:fp.write(data)
    require(tree(dest)==tree(source),"reconstructed release differs")
    controls=0
    for name,subset in zip(OUTPUT[:2],expected,strict=True):
        data=raw[name]
        zero=bytearray(data)
        zero[len(zero)//2]^=1
        for wrong in (bytes(zero),data+b"unlisted",encode({"../invalid":b"x"})):
            try:readzip(wrong,None if len(wrong)<1000 else subset)
            except (ValueError,BadZipFile,KeyError):controls+=1
            else:raise ValueError("archive mutation accepted")
    return len(files),len(set.union(*expected)),controls

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--out",required=True,type=Path)
    o=cli.parse_args()
    root=BASE.parent
    dest=o.out.resolve()
    require(not dest.is_relative_to(root),"choose an output directory outside the source package")
    print("files, extracted files, negative tests",rebuild(root,dest))

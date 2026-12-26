# SPDX-License-Identifier: Apache-2.0
"""Recreate the public manuscript in a fresh directory, using the pinned TeX cache."""
from pathlib import Path
import argparse, hashlib, os, re, shutil, subprocess

ENGINE="99ffcfdbf1ebf8bdda9e791942e3d06aedb12463fddc33f07de6f5211c8bf08d"
RELEASE="f61ce51f0b0ade1015b7de7ef368541c5424e9756ecbd0d7af97d6d48030845f"
BUNDLE="6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c"
EPOCH="1798243200"
ALARM=re.compile(r"(?im)^!|(?:^|\s)warning(?:\s*[:\-]|\s+on\s+)|"
      r"\b(?:overfull|underfull|badness|undefined references|missing character)\b|"
      r"(?:^|\s)error:|fatal error|^I couldn't open|^I found no|^There's no|^Repeated entry")
SOURCES={"setup.tex","main.tex","body.tex","references.bib"}

def need(ok,txt):
    if not ok: raise ValueError(txt)

def sha(p):
    with Path(p).open("rb") as fp:
        return hashlib.file_digest(fp,"sha256").hexdigest()

def environment(cache,tmp):
    tmp.mkdir(parents=True)
    env={k:v for k,v in os.environ.items() if not k.startswith(("TEX","BIB","TECTONIC","SOURCE_DATE"))}
    env.update(TMP=str(tmp),TEMP=str(tmp),TMPDIR=str(tmp),TZ="UTC",SOURCE_DATE_EPOCH=EPOCH,
               TECTONIC_CACHE_DIR=str(cache))
    return env

def render(source,folder,cache,engine,*,wrapper=None,extras=None,refs=6,fetch=False):
    need(not folder.exists() and not folder.is_relative_to(source),"use an empty separate output folder")
    if os.name=="nt": need(sha(engine)==ENGINE,"check the Windows Tectonic 0.17.0 binary")
    need(set(p.name for p in source.iterdir())==SOURCES,"unexpected manuscript files")
    folder.mkdir(parents=True)
    env=environment(cache,folder/"tmp")
    version=subprocess.check_output([engine,"--version"],cwd=folder,env=env,text=True)
    need(version.strip()=="Tectonic 0.17.0","check the Tectonic release")
    for name in SOURCES:
        if name=="main.tex" and wrapper is not None:
            (folder/name).write_bytes(wrapper.encode())
        else:
            shutil.copyfile(source/name,folder/name)
    for name,data in (extras or {}).items():
        need(Path(name).name==name and name not in SOURCES,"invalid additional file")
        (folder/name).write_bytes(data)
    flags=[] if fetch else ["-C"]
    with (folder/"run.log").open("xb") as log:
        r=subprocess.run([engine,*flags,"-k","--keep-logs","main.tex"],env=env,cwd=folder,
                         stdout=log,stderr=subprocess.STDOUT)
    need(r.returncode==0,"TeX failed, inspect run.log")
    idx=cache/"bundles/hashes"
    need(any(p.name.endswith("default_bundle_v33.tar") and p.read_text().strip()==BUNDLE
             for p in idx.iterdir()),"check the v33 bundle index")
    for sample in ("Warning--empty", "LaTeX Warning: undefined","Overfull \\hbox","Underfull \\vbox",
                   "Missing character: ?","! error","Package foo Warning: sample","Repeated entry"):
        need(ALARM.search(sample),"broken diagnostics filter")
    for name in ["run.log","main.log"]+(["main.blg"] if refs else []):
        t=(folder/name).read_text(encoding="utf8",errors="replace")
        need(t and not ALARM.search(t),f"diagnostic in {name}")
    if refs:
        bbl=(folder/"main.bbl").read_text(encoding="utf8")
        need(bbl.count("\\bibitem{")==refs,"bibliography size mismatch")
    return folder/"main.pdf"

def rebuild(root,out,cache,engine):
    ref=root/"Minimum-sensitivity.pdf"
    hashes=[sha(render(root/"paper",out/n,cache,engine)) for n in ("a","b")]
    need(hashes==[sha(ref)]*2,"typeset PDF bytes changed")
    return hashes[0]

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for k in ["out","cache","engine"]:
        ap.add_argument("--"+k,type=Path,required=True)
    opts=ap.parse_args()
    print(rebuild(Path(__file__).resolve().parents[1],opts.out.resolve(),
                  opts.cache.resolve(),opts.engine.resolve()))

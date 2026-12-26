# SPDX-License-Identifier: Apache-2.0
"""Network preparation for the separate offline checks. Run from an unmodified source copy."""
from pathlib import Path
import argparse,json,os,shutil,subprocess,sys
BASE=Path(__file__).resolve().parent
sys.path.insert(0,str(BASE))
from kernels import program, call, need, sha
from offline import pins
from proof import source_gate, LIBRARY
from typeset import render
from sources import verify_all

def prepare(root,folder,lean):
    # Clone precisely the nine commits named in the Lake file. No update step.
    source_gate(root/"lean")
    target=folder/"project"
    need(not target.exists(),"select a fresh preparation directory")
    shutil.copytree(root/"lean",target)
    tmp=folder/"temporary"
    tmp.mkdir()
    e={k:v for k,v in os.environ.items() if not k.startswith(("LAKE_","LEAN_","ELAN_","GIT_"))}
    e.update(PATH=str(lean)+os.pathsep+os.environ["PATH"],LEAN_SYSROOT=str(lean.parent),
            TMP=str(tmp),TEMP=str(tmp),TMPDIR=str(tmp),GIT_TERMINAL_PROMPT="0",
            GIT_ALLOW_PROTOCOL="https",GIT_OPTIONAL_LOCKS="0",MATHLIB_NO_CACHE_ON_UPDATE="1",
            MATHLIB_CACHE_DIR=str(folder/"cache"),XDG_CACHE_HOME=str(folder/"cache-home"),
            LEAN_NUM_THREADS="1")
    deps=target/".lake/packages"
    deps.mkdir(parents=True)
    spec=json.loads((target/"lake-manifest.json").read_text(encoding="utf8"))
    for row in spec["packages"]:
        key=row["name"]
        if not key.isalnum() or not row["url"].startswith("https://github.com/"):
            raise ValueError("unexpected dependency")
        p=deps/key
        p.mkdir()
        for i,args in enumerate((["init","-q"],["remote","add","origin",row["url"]],
                    ["fetch","-q","--depth=1","--no-tags","origin",row["rev"]],
                    ["checkout","-q","--detach",row["rev"]])):
            call(["git","-c","core.autocrlf=false",*args],e,p,folder/f"{key}-{i}.log")
        if key=="proofwidgets":
            # Lake uses the Git tag at HEAD to locate the matching widget release.
            tag=row["inputRev"]
            need(tag=="v0.0.57","unexpected widget tag")
            ref="refs/tags/"+tag
            call(["git","fetch","-q","--depth=1","origin",ref+":"+ref],e,p,folder/"widget-tag.log")
            known=call(["git","rev-parse",tag+"^{commit}"],e,p,folder/"widget-rev.log")
            need(known.strip()==row["rev"],"widget tag moved")
        print("Fetched",key,flush=True)
    pins(target,deps,e)
    lake=program(lean,"lake")
    call([lake,"exe","cache","get",*sorted(LIBRARY)],e,target,folder/"cache-get.log")
    need(pins(target,deps,e),"missing cached Lean libraries")
    print("Dependency directory",deps,flush=True)

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out",type=Path,required=True)
    ap.add_argument("--lean-bin",type=Path)
    ap.add_argument("--engine",type=Path)
    ap.add_argument("--references",action="store_true")
    o=ap.parse_args()
    folder=o.out.resolve()
    root=BASE.parent
    need(not folder.is_relative_to(root),"prepare dependencies outside the source tree")
    folder.mkdir(parents=True,exist_ok=True)
    need(o.lean_bin or o.engine or o.references,"select at least one preparation step")
    if o.lean_bin:prepare(root,folder,o.lean_bin.resolve())
    if o.references: print("Sources",verify_all(folder/"references",True))
    if o.engine:
        pdf=render(root/"paper",folder/"tex-test",folder/"tex-cache",o.engine.resolve(),fetch=True)
        need(sha(pdf)==sha(root/"Minimum-sensitivity.pdf"),"public rendering differs")
        print("TeX cache ready")

# SPDX-License-Identifier: Apache-2.0
"""Reproduce the mathematical, reference and archive checks locally. Use a fresh output path."""
import argparse,hashlib,json,sys,os
from pathlib import Path
BASE=Path(__file__).resolve().parent
sys.path.insert(0,str(BASE))
from offline import tree
from proof import full_check
from kernels import sha, need, emit, program
from fidelity import inspect, check_aux
from archive import make, payload, OUTPUT
from typeset import rebuild
from evidence import run
import mpmath,pypdf

FIXTURES="dea987e8b3093603066672cd082f086122a150813347e78d415dae229089fc1c"
WIN={"lean":"f59b0c515f65dbf96526279d77fb43152f76bdd77f5fb94f387b75139fafe68c",
     "lake":"864d733fc2903cacaac67a5f705fa8dce917629c98c3a185d314e2f9860e7367"}
PAPER={"body.tex":"e908566f670b90ad16bacdd1743cd304353030d66ea7d4eaf7e7238941200bc4",
       "main.tex":"660da4b029b64eccce4ec2f81a09998485a92fd8f65f3ba8538d7e609837fd17",
       "references.bib":"784921fe51ae26ddda6d23c2ac1b344743f6bf39cee0062509ed6a09fbc69f10",
       "setup.tex":"a9ccffa95ddc7a059f0001da2fd2f3ab77fd292b116e710e7ca96e6a3b3e03a5"}

def numerical(out):
    values=run()
    emit(out/"evidence.json",values)
    c=values["counts"]
    digest=hashlib.sha256(json.dumps(values,sort_keys=True,separators=(",",":")).encode()).hexdigest()
    need(digest==FIXTURES,"independent finite results changed")
    return ("G3 dps="+str(values["dps"])+" "+" ".join(f"{k}={v}" for k,v in c.items()))

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    for flag in ("out","deps","lean-bin","checker","references","cache","engine"):
        cli.add_argument("--"+flag,type=Path,required=True)
    opts=cli.parse_args()
    root=BASE.parent
    out=opts.out.resolve()
    need(not out.is_relative_to(root),"use a fresh external output directory")
    out.mkdir(parents=True)
    deps,lean,checker,lit,cache,engine=(x.resolve() for x in
        (opts.deps,opts.lean_bin,opts.checker,opts.references,opts.cache,opts.engine))
    need(not cache.is_relative_to(root),"use a separate TeX cache")
    need(mpmath.__version__=="1.3.0" and pypdf.__version__=="7.4.2","check requirements.txt")
    if os.name=="nt":
        for name,pin in WIN.items():need(sha(program(lean,name))==pin,"different Windows "+name+" binary")
    initial=tree(root)
    given=set(initial)-set(OUTPUT)
    need(given==set(payload(root)),"use a clean extraction without build products or version control files")
    need(tree(root/"paper")==PAPER,"check manuscript source identity")
    literature=inspect(root,lit)
    hashes=make(root)
    for name,data in hashes.items():
        if (root/name).exists():
            need((root/name).read_bytes()==data,"release archive mismatch")
        (out/name).write_bytes(data)
    typeset=rebuild(root,out/"publication",cache,engine)
    for j in ("a","b"):check_aux(out/"publication"/j/"main.aux")
    third=numerical(out)
    rows=[]
    idx=full_check(root,out/"kernel",deps,lean,checker,stage=rows.append)
    need(idx["declarations"]==2006 and len(rows)==5,"unexpected kernel report size")
    need(tree(root)==initial,"input files changed during verification")
    rows.insert(2,third)
    rows.append(literature)
    rows.append(f"PUBLIC pdf={typeset} builds=2 warnings=0 box_diagnostics=0 rebuilt_archives=2")
    for line in rows:print(line,flush=True)

if __name__=="__main__": main()

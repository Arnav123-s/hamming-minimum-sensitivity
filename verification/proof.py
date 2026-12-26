# SPDX-License-Identifier: Apache-2.0
"""Check every proof source, the independent type assignments, and the imported kernel graph."""
from pathlib import Path
import hashlib, json, os, re, shutil
from kernels import (call, need, emit, sha, PIN, HEADS, WITNESSES, DONOR, MODULES,
                     ALLOWED, MATH, HERE, program, compare, tooling, external)
from offline import build_pinned, tree, reviewed, check_file_controls

LIBRARY = {"Mathlib.Data.Finset.Fold","Mathlib.Data.Finset.Card","Mathlib.Data.Fintype.Defs"}
BANNED = re.compile(r"(?<![\w'])("
    r"sorry|sorryAx|admit|axiom|axioms?|unsafe|partial|implemented_by|native_decide|"
    r"ofReduce\w*|trustCompiler|extern|bypass|run_tac|run_cmd|elab|macro|syntax|"
    r"initialize|builtin_initialize|opaque|irreducible_def)(?![\w'])")
AX_LINE = re.compile(r"^#print axioms (Hamming\.[A-Za-z0-9_.]+)$")

def lint(text):
    lines = text.splitlines()
    plain = "\n".join(l for l in lines if not AX_LINE.fullmatch(l))
    need(not BANNED.search(plain), "forbidden token")
    need(not re.search(r"[\x00-\x08\x0b-\x1f\u200b-\u200f\u202a-\u202e\u2066-\u2069\ufeff]",plain),
         "control character in proof")
    for line in lines:
        if "set_option" in line:
            need(re.fullmatch(r"set_option maxHeartbeats [1-9]\d*",line),"unexpected option")
        if line.lstrip().startswith("#"):
            need(AX_LINE.fullmatch(line),"unexpected command")

def source_gate(src):
    file_table = reviewed(src)
    paths={Path(*m.split(".")).with_suffix(".lean").as_posix():m for m in MODULES}
    need(set(file_table)==set(paths)|{"lakefile.toml","lake-manifest.json","lean-toolchain"},"unexpected proof files")
    reports=[]
    deps=set()
    for p,m in paths.items():
        text=(src/p).read_text(encoding="utf8")
        lint(text)
        imps=re.findall(r"(?m)^import ([A-Za-z0-9_.]+)$",text)
        need(imps and len(imps)==len(set(imps)) and
             len(imps)==len(re.findall(r"(?m)^\s*import\s+",text)),"malformed imports "+m)
        need(all(d in LIBRARY or d in MODULES[:MODULES.index(m)] for d in imps),"unexpected imports "+m)
        deps.update(imps)
        reports += [mt[1] for line in text.splitlines() if (mt:=AX_LINE.fullmatch(line))]
    need(deps==set(MODULES[:-1])|LIBRARY,"orphan modules or missing imports")
    need(reports==list(HEADS)+list(WITNESSES),"report list incomplete")
    for p in ("lakefile.toml","lake-manifest.json","lean-toolchain"):
        need(not BANNED.search((src/p).read_text(encoding="utf8")),"configuration token")
    need(sha(src/"lake-manifest.json")=="2b82ea7726ad005c3fdcc6146bfe5859f12067ee716d3f56ed05b6065a10fc06",
         "unrecognized project manifest")
    import tomllib
    cfg=tomllib.loads((src/"lakefile.toml").read_text(encoding="utf8"))
    need(cfg==dict(name="Hamming",version="1.0.0",defaultTargets=["Hamming"],
          require=[dict(name="mathlib",git="https://github.com/leanprover-community/mathlib4",rev=MATH)],
          lean_lib=[dict(name="Hamming")]),"unexpected build options")
    tests = ["sorry","admit","axiom test : False","unsafe def f := true","native_decide",
             "Lean.ofReduceBool","Lean.ofReduceNat","Lean.trustCompiler","@[implemented_by t]",
             "set_option debug.skipKernelTC true","run_cmd", "partial def f := f"]
    for snippet in tests:
        try: lint(snippet)
        except ValueError: continue
        raise ValueError("source mutation escaped")
    lint("#print axioms Hamming.lift\nexample : 1 = 1 := by decide +kernel")
    return len(file_table), len(tests)

def axioms(text):
    need("error:" not in text and "warning:" not in text,"compiler diagnostics")
    rows = {}
    for key, vals in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]",text):
        names=sorted(s.strip() for s in vals.split(","))
        need(key not in rows and set(names)<=set(ALLOWED),"unknown or duplicate axiom report")
        rows[key]=names
    need(set(rows)==set(HEADS)|set(WITNESSES),"missing axiom report")
    return rows

def direct(project,libs,env,out,lean):
    objects=out/"objects"
    environment=dict(env,LEAN_PATH=os.pathsep.join(map(str,[objects]+libs)))
    for m in MODULES:
        name=Path(*m.split("."))
        obj=objects/name.with_suffix(".olean")
        obj.parent.mkdir(parents=True,exist_ok=True)
        log=call([lean,"-j1","-o",obj,name.with_suffix(".lean")],environment,project,out/(m+".log"))
        if m=="Hamming":
            reports=axioms(log)
            emit(out/"axioms.json",reports)
        else:
            need(not log.strip(),"nonempty direct compilation log for "+m)
    return environment,reports

def type_checks(lean,env,out):
    a=(HERE/"Statements.lean").read_text(encoding="utf8")
    (out/"Claims.lean").write_text(a,encoding="utf8")
    text=call([lean,"-j1","Claims.lean"],env,out,out/"claims.log")
    need(text.count(" : ∀ {")==3 and "warning:" not in text,"unclear type assignments")
    lines=a.replace("open Hamming","set_option pp.fullNames true\nopen Hamming").splitlines()
    changed=[]
    for head in HEADS:
        k=lines.index("  @"+head)
        lines[k]="  @"+DONOR
        changed.append(k+1)
    (out/"Wrong.lean").write_text("\n".join(lines)+"\n",encoding="utf8")
    wrong=call([lean,"-j1","Wrong.lean"],env,out,out/"assign-reject.log",good=False)
    err=re.findall(r"Wrong\.lean:(\d+):\d+: error: ([^\r\n]+)",wrong)
    need([int(i) for i,_ in err]==changed and all("type mismatch" in v for _,v in err)
         and wrong.count(DONOR)==len(HEADS),"wrong declaration assignments not caught")
    return len(changed)

def trace(lean,env,out):
    original=(HERE/"Trace.lean").read_text(encoding="utf8")
    (out/"Trace.lean").write_text(original,encoding="utf8")
    text=call([lean,"-j1","-s","65536","Trace.lean"],env,out,out/"graph.log")
    m=re.search(r"GRAPH roots=(\d+) helpers=0 declarations=(\d+) forbidden=0 axioms=\[([^\]]+)\]",text)
    need(m and not any(s in text for s in ("warning:","error:","FORBIDDEN ","HELPER ")),"graph diagnostic")
    need({s.strip() for s in m[3].split(",")}<=set(ALLOWED),"graph contains an unapproved axiom")
    need(set(re.findall(r"(?m)^PROJECT (\S+)$",text))==set(MODULES),"module coverage")
    names=sorted(json.dumps(json.loads(line[5:]),ensure_ascii=False,separators=(",",":"))
                 for line in text.splitlines() if line.startswith("NODE "))
    need(len(names)==len(set(names))==int(m[2]),"inconsistent transitive coverage")
    return dict(roots=int(m[1]),declarations=int(m[2]),closure=hashlib.sha256("\n".join(names).encode()).hexdigest())

def attribute_test(lean,env,out):
    p=out/"control"
    p.mkdir()
    original=Path(env["LEAN_PATH"].split(os.pathsep)[0])
    shutil.copyfile(original/"Hamming.olean",p/"Hamming.olean")
    shutil.copytree(original/"Hamming",p/"Hamming")
    canary="import Hamming\nnoncomputable def importedFlag : Nat → String := Nat.repr\n"
    lint(canary)
    (p/"Hamming/Control.lean").write_text(canary,encoding="utf8")
    e=dict(env,LEAN_PATH=str(p)+os.pathsep+env["LEAN_PATH"])
    call([lean,"-j1","-o","Hamming/Control.olean","Hamming/Control.lean"],e,p,p/"control.log")
    src=(HERE/"Trace.lean").read_text(encoding="utf8")
    (p/"Inspect.lean").write_text(src.replace("import Hamming\n","import Hamming.Control\n"),encoding="utf8")
    log=call([lean,"-j1","-s","65536","Inspect.lean"],e,p,p/"control-graph.log",good=False)
    need("FORBIDDEN Nat.repr via importedFlag" in log and "proof graph rejected" in log,
         "library implementation control missed")
    return 1

def full_check(source,out,deps,leanbin,checker,stage=print):
    out.mkdir(parents=True)
    src=source/"lean"
    start=tree(src)
    files,neg=source_gate(src)
    controls=check_file_controls(src)
    project,libs,env=build_pinned(src,deps,out,leanbin)
    lean,lake=program(leanbin,"lean"),program(leanbin,"lake")
    e,ax=direct(project,libs,env,out,lean)
    types=type_checks(lean,e,out)
    gr=trace(lean,e,out)
    ctrl=attribute_test(lean,e,out)
    need(tree(src)==start and all(sha(project/k)==v for k,v in start.items()),"proof sources changed")
    stage(f"G1 kernel=4.19.0 lake=offline direct={len(MODULES)} files={files} roots={gr['roots']} "
          f"closure={gr['declarations']} helpers=0 forbidden=0 source_rejections={neg} attribute_rejections={ctrl} file_rejections={controls}")
    stage(f"G2 headlines={len(HEADS)} witnesses={len(WITNESSES)} reports={len(ax)} extra_axioms=0 "
          f"wrong_assignments_rejected={types}")
    tools=tooling(lake,env,out)
    data,idx,match,counts,rejected=compare(e,project,out,tools)
    need(gr==dict(roots=sum(counts.values()),declarations=idx["declarations"],closure=idx["closure"]),
         "graph and export disagree")
    lake_path=project/".lake/build/lib/lean"
    other=dict(env,LEAN_PATH=os.pathsep.join(map(str,[lake_path]+libs)))
    second=call([tools[1],data,*MODULES],other,project,out/"match-lake.log")
    need(second.strip()==match,"Lake and direct terms differ")
    accepted,reject,log_checks=external(checker,e,project,tools,data,idx)
    need(len(reject)==2*len(HEADS),"incomplete negative tests")
    stage(match)
    stage(accepted)
    stage(f"G4 lake_match=1 direct_match=1 names={gr['closure']} "
          f"wrong_bodies={len(HEADS)} wrong_types={len(HEADS)} independent_rejections={len(reject)} coverage_rejections={rejected} diagnostic_rejections={log_checks}")
    return idx

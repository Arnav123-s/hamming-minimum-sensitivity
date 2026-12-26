# SPDX-License-Identifier: Apache-2.0
"""Rebuild the proof-only export, check it against compiled Lean, and attack each claim."""
from pathlib import Path
import os, re, shutil, subprocess, sys
from stream import (ALLOWED, HEADS, DONOR, CHECKER_WIN, KERNEL, sha, need, emit,
                    inventory, substitute, run_kernel)

HERE = Path(__file__).resolve().parent
MODULES = ["Hamming.Folds","Hamming.Select","Hamming.Gather","Hamming.Enumerate","Hamming.Box","Hamming.Model","Hamming.Testable","Hamming.PlainEquiv","Hamming.Local","Hamming.Witness","Hamming.Partial","Hamming.Gate","Hamming.Bridge","Hamming.Digits","Hamming.Prefix","Hamming.Tickets","Hamming.Incident","Hamming.Owner","Hamming.Capacity","Hamming.Universal","Hamming.Cyclic","Hamming.Checksum","Hamming.Switch","Hamming.Lift","Hamming.Threshold","Hamming.Sizes","Hamming.Attainable","Hamming.Limits","Hamming"]
WITNESSES = ["Hamming.Checks.two_neighbors","Hamming.Checks.two_directions","Hamming.Checks.diagonal_essential","Hamming.Checks.diagonal_onto","Hamming.Checks.need_essential","Hamming.Checks.need_alphabet","Hamming.Checks.need_dimension","Hamming.Checks.distinct_sites","Hamming.Checks.all_sites_essential","Hamming.Checks.need_full_cube","Hamming.Checks.ternary_turn","Hamming.gate_data","Hamming.gate_fixed","Hamming.gate_limit","Hamming.gate_tight","Hamming.blank_move","Hamming.Checks.no_empty_decoder","Hamming.Checks.excessive_data","Hamming.essential_iff","Hamming.neighbor_count","Hamming.sensitivity_max"]
PIN = "leanprover/lean4:v4.19.0"
MATH = "c44e0c8ee63ca166450922a373c7409c5d26b00b"

def program(folder, name):
    file = Path(folder)/(name + (".exe" if os.name == "nt" else ""))
    need(file.is_file(), "missing executable " + name)
    return file.resolve()

def call(argv, env, cwd, log, good=True, data=None):
    with log.open("xb") as handle:
        if data is not None:
            with data.open("xb") as stream:
                r = subprocess.run(argv,env=env,cwd=cwd,stdout=stream,stderr=handle)
        else:
            r = subprocess.run(argv,env=env,cwd=cwd,stdout=handle,stderr=subprocess.STDOUT)
    text = log.read_text(encoding="utf-8",errors="strict")
    if (r.returncode == 0) != good:
        raise RuntimeError(f"{log.name} unexpected exit {r.returncode}\n{text[-850:]}")
    return text

def tooling(lake, bare, out):
    p = out/"export"
    shutil.copytree(HERE/"export",p)
    shutil.copyfile(HERE/"KernelDiff.lean",p/"KernelDiff.lean")
    need((p/"lean-toolchain").read_text().strip()==PIN,"wrong export toolchain")
    for name in ("emitproof","readproof"):
        log = call([lake,"--no-cache","--wfail","build",name],bare,p,out/(name+".log"))
        need("warning:" not in log.lower() and "error:" not in log.lower(),"tool build diagnostic")
    return [program(p/".lake/build/bin",x) for x in ("emitproof","readproof")]

# The sizes are fixed for this particular release. Keep the per-module
# census in addition to the independent total from the exported stream.
CENSUS=dict(zip(MODULES,[27,12,21,24,11,17,6,4,8,22,10,22,8,4,16,29,7,8,6,6,15,22,5,3,9,9,2,5,0],strict=True))
EXPECTED_SUCCESS="""axiom propext {a b : Prop} : Iff a b → Eq a b

axiom Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} : r a b → Eq (Quot.mk r a) (Quot.mk r b)

axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α

Checked 2006 declarations with no errors"""
EXPECTED_PANIC=(r"thread 'main' \(\d+\) panicked at src[\\/]tc\.rs:955:71:\n"
                r"assertion failed: self\.def_eq\(u, v\)\n"
                r"note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace")

def positive(code,log):
    need(code==0 and log.strip()==EXPECTED_SUCCESS,"Nanoda did not accept")

def negative(code,log):
    need((code==101 if os.name=="nt" else code!=0) and
         re.fullmatch(EXPECTED_PANIC,log.strip()) is not None,"unexpected kernel rejection")

def log_controls(ok,bad):
    checks=[
        (positive,0,"error\n"+ok),
        (positive,0,ok+"\n"+ok.splitlines()[-1]),
        (positive,0,ok.splitlines()[0]+"\n"+ok),
        (positive,0,ok.replace("Nonempty α → α","False")),
        (positive,1,ok),
        (negative,101,bad.replace("RUST_BACKTRACE","OTHER")),
        (negative,101,bad.replace("self.def_eq(u, v)","unrelated error")),
        (negative,101,bad+"\n"+ok),
        (negative,0,bad)]
    rejected=0
    for check,code,log in checks:
        try:check(code,log)
        except ValueError:rejected+=1
        else:raise ValueError("kernel diagnostic mutation accepted")
    return rejected

def coverage(v,idx,module_counts):
    need(module_counts==CENSUS,"module coverage mismatch")
    all_counts=[idx["declarations"],idx["bodies"],idx["rules"],sum(module_counts.values()),0,idx["expressions"]]
    need(v==all_counts and all(v[i]>0 for i in (0,1,2,3,5)),"coverage mismatch")

def compare(env, project, out, tools):
    writer, reader = tools
    data = out/"proof.ndjson"
    trace = call([writer,*MODULES],env,project,out/"export.log",data=data)
    module_counts = {k:int(v) for k,v in re.findall(r"(?m)^MODULE (\S+) (\d+)",trace)}
    expected=[f"MODULE {key} {num}" for key,num in CENSUS.items()]+["ROOTS 338","EXPORTED 2006"]
    need(trace.splitlines()==expected,"module trace mismatch")
    need(set(module_counts)==set(MODULES) and module_counts["Hamming"]==0,"wrong module set")
    need(all(v>0 for k,v in module_counts.items() if k!="Hamming"),"empty proof module")
    need(all(x not in trace.lower() for x in ("nonlogical","panic","warning:","error:")),"export diagnostic")
    idx = inventory(data)
    need(f"EXPORTED {idx['declarations']}\n" in trace,"wrong export size")
    emit(out/"inventory.json",idx)
    found = call([reader,data,*MODULES],env,project,out/"match.log")
    m = re.fullmatch(r"MATCH (\d+) types (\d+) bodies (\d+) rules (\d+) roots (\d+) helpers (\d+) expressions",found.strip())
    need(m,"independent environment comparison inconclusive")
    v = list(map(int,m.groups()))
    coverage(v,idx,module_counts)
    rejected=0
    for i in range(len(v)):
        bad=v.copy()
        bad[i]=0 if bad[i] else 1
        try:coverage(bad,idx,module_counts)
        except ValueError as exc:
            if str(exc)!="coverage mismatch":raise
            rejected+=1
        else:raise ValueError("tampered coverage accepted")
    opposite=module_counts.copy()
    opposite["Hamming.Select"]+=1
    opposite["Hamming.Gather"]-=1
    try:coverage(v,idx,opposite)
    except ValueError as exc:
        need(str(exc)=="module coverage mismatch","wrong per-module diagnostic")
        rejected+=1
    else:raise ValueError("offsetting census changes accepted")
    need(sha(data)==idx["digest"],"export changed during comparison")
    return data, idx, found.strip(), module_counts, rejected

def external(checker, env, project, tools, data, idx):
    need(os.name!="nt" or sha(checker)==CHECKER_WIN, "wrong Windows checker")
    code, log = run_kernel(checker,data,env)
    accept = f"Checked {idx['declarations']} declarations with no errors"
    positive(code,log)
    need(log.strip().splitlines()[-1]==accept,"wrong external count")
    need(sha(data)==idx["digest"],"export changed")
    results=[]
    for field in ("value","type"):
        for head in HEADS:
            folder = data.parent/("reject-"+field+"-"+head)
            folder.mkdir()
            bad = folder/"wrong.ndjson"
            change = substitute(data,bad,idx,head,field)
            code, text = run_kernel(checker,bad,env)
            negative(code,text)
            fail = call([tools[1],bad,*MODULES],env,project,folder/"match.log",good=False)
            need(fail.strip()==f"uncaught exception: line {change['line']} term mismatch at {head}, {field}","reader missed tamper")
            need(sha(bad)==change["sha256"],"mutant changed")
            change.update(nanoda_exit=code,reader="expected mismatch")
            emit(folder/"mutation.json",change)
            results.append(change)
    need(sha(data)==idx["digest"],"export changed by negative tests")
    return accept, results, log_controls(log.strip(),text.strip())

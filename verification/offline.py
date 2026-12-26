# SPDX-License-Identifier: Apache-2.0
"""Use a prepared dependency directory without changing it. Ignore ambient Lean paths."""
import os, sys, json, shutil, subprocess, hashlib, re, time
from pathlib import Path
from kernels import PIN, MATH, KERNEL, call, program, need, sha, emit, MODULES

def env_for(bindir,temp):
    e = dict(os.environ)
    for k in list(e):
        if k.startswith(("LEAN_", "LAKE_", "ELAN_", "GIT_", "SSH_")):
            del e[k]
    temp.mkdir(parents=True)
    e.update(PATH=str(bindir)+os.pathsep+os.environ["PATH"],LEAN_NUM_THREADS="1",
             LEAN_SYSROOT=str(bindir.parent), MATHLIB_NO_CACHE_ON_UPDATE="1",
             GIT_ALLOW_PROTOCOL="file", GIT_TERMINAL_PROMPT="0",GIT_OPTIONAL_LOCKS="0",
             TMP=str(temp),TEMP=str(temp),TMPDIR=str(temp),PYTHONDONTWRITEBYTECODE="1",
             PIP_NO_INDEX="1",CARGO_NET_OFFLINE="true", NO_PROXY="",no_proxy="")
    for k in ("HTTP_PROXY","HTTPS_PROXY","ALL_PROXY","http_proxy","https_proxy","all_proxy"):
        e[k]="http://127.0.0.1:9"
    return e

def tree(p):
    files = {}
    for f in p.rglob("*"):
        need(not f.is_symlink() and not getattr(f,"is_junction",lambda:False)(),"link in source tree")
        if f.is_file():
            files[f.relative_to(p).as_posix()]=sha(f)
    return files

PROJECT_DIGEST="44894bafc1039fd81890e4c65820fcb349e7aa29cfb5eb0270adb2b92433e0e7"

def check_identity(files):
    text=json.dumps(files,sort_keys=True,separators=(",",":")).encode("utf8")
    need(len(files)==32 and hashlib.sha256(text).hexdigest()==PROJECT_DIGEST,
         "reviewed proof tree differs")

def reviewed(src):
    files=tree(src)
    check_identity(files)
    return files

def check_file_controls(src):
    original=reviewed(src)
    count=0
    for path in sorted(original):
        data=(src/path).read_bytes()
        if path=="Hamming/Folds.lean":
            altered=data.replace(b"s.fold Nat.max 0 f",b"s.fold Nat.min 0 f",1)
        elif path=="Hamming/Enumerate.lean":
            altered=data.replace("⟨fins n, mem_fins⟩".encode(),"⟨∅, mem_fins⟩".encode(),1)
        elif path=="Hamming/Box.lean":
            altered=data.replace(b"attribute [scoped instance] funType",b"-- disabled",1)
        else:
            altered=data+b" "
        need(altered!=data,"no change in corruption control")
        bad=original.copy()
        bad[path]=hashlib.sha256(altered).hexdigest()
        try:check_identity(bad)
        except ValueError as ex:
            need(str(ex)=="reviewed proof tree differs","unexpected integrity exception")
            count+=1
        else:raise ValueError("unrecognized change in "+path)
    return count

def copy_deps(deps,dest,env,log):
    need(not dest.exists() and not dest.is_relative_to(deps),"new dependency tree needed")
    dest.parent.mkdir(parents=True,exist_ok=True)
    if os.name == "nt":
        with log.open("xb") as fp:
            rc=subprocess.run(["robocopy",str(deps),str(dest),"/E","/XJ","/R:1","/W:1","/NFL","/NDL","/NP"],
                              env=env,stdout=fp,stderr=subprocess.STDOUT).returncode
        need(rc in (0,1),"incomplete dependency copy")
    else:
        shutil.copytree(deps,dest,symlinks=True)

def pins(project,deps,env):
    lock=json.loads((project/"lake-manifest.json").read_text(encoding="utf-8"))
    need(lock["name"]=="Hamming" and lock["packagesDir"]==".lake/packages","bad lock layout")
    packages={d["name"]:d for d in lock["packages"]}
    need(len(lock["packages"])==len(packages)==9,"incomplete lock")
    want={d["name"]:d["rev"] for d in json.loads((deps/"mathlib/lake-manifest.json").read_text(encoding="utf-8"))["packages"]}
    need(dict(want,mathlib=MATH)=={k:d["rev"] for k,d in packages.items()},"dependency mismatch")
    need(set(p.name for p in deps.iterdir() if p.is_dir())==set(packages),"unexpected dependency")
    libs=[]
    for k,d in sorted(packages.items()):
        p=deps/k
        def git(*args):
            return subprocess.check_output(["git","--no-optional-locks","-C",p,*args],env=env).decode("utf-8").strip()
        need(d["type"]=="git" and git("rev-parse","HEAD")==d["rev"],"unverified revision "+k)
        need(git("remote","get-url","origin").removesuffix(".git")==d["url"].removesuffix(".git"),"wrong upstream "+k)
        need(not git("diff","--name-only","HEAD","--"),"modified dependency "+k)
        need(not git("ls-files","--others","--exclude-standard","--","*.lean"),"extra Lean source "+k)
        lib=p/".lake/build/lib/lean"
        if lib.is_dir(): libs.append(lib)
    return libs

def build_pinned(source, deps, out, bindir):
    project=out/"project"
    env=env_for(bindir,out/"temp")
    lean=program(bindir,"lean")
    lake=program(bindir,"lake")
    need((source/"lean-toolchain").read_text().strip()==PIN,"wrong Lean pin")
    ver=call([lean,"--version"],env,out,out/"compiler.log")
    need("version 4.19.0," in ver and KERNEL[:12] in ver,"wrong compiler")
    origin=tree(source)
    shutil.copytree(source,project)
    need(tree(project)==origin,"source copy mismatch")
    packages=project/".lake/packages"
    copy_deps(deps,packages,env,out/"copy.log")
    libs=pins(project,packages,env)
    build=call([lake,"--no-cache","--wfail","build"],env,project,out/"lake.log")
    need("Build completed successfully." in build and not re.search(
        r"(?im)\b(error|warning):|downloading|cloning|fetching",build),"unclean Lake build")
    need(all((project/".lake/build/lib/lean"/Path(*m.split(".")).with_suffix(".olean")).is_file()
             for m in MODULES),"incomplete Lake output")
    need(all(sha(project/k)==h for k,h in origin.items()),"Lake changed source")
    need(libs==pins(project,packages,env),"dependency change")
    return project,libs,env

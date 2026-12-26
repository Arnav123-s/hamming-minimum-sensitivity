# SPDX-License-Identifier: Apache-2.0
"""Strict inventory and isolated proof and type corruption tests for a Nanoda stream."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

HEADS = ("Hamming.universal", "Hamming.lift", "Hamming.attainable")
DONOR = "Hamming.Checks.diagonal_onto"
ALLOWED = ("propext", "Classical.choice", "Quot.sound")
KERNEL = "6caaee842e9495688c1567e78c0e68dbb96942aa"
CHECKER_WIN = "de57d9dd7f647eb57398bc3dab4dcaa1d64f961f3f49964d5455fbddc73b35a8"


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(p):
    with Path(p).open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def unique(items):
    obj = {}
    for key, val in items:
        need(key not in obj, "duplicate JSON key " + key)
        obj[key] = val
    return obj


def decode(b):
    return json.loads(b, object_pairs_hook=unique)


def emit(p, obj):
    with p.open("xb") as f:
        f.write((json.dumps(obj, indent=2, ensure_ascii=False, sort_keys=True) + "\n").encode())


def inventory(path):
    names = [()]
    labels = {tuple(t.split(".")): t for t in (*HEADS, DONOR)}
    records, declared, axioms = {}, set(), []
    total_e = 0
    bodies = rules = 0
    total_l = 1
    offset = 0
    with path.open("rb") as src:
        line = src.readline()
        meta = decode(line)["meta"]
        need(meta["lean"] == {"githash": KERNEL, "version": "4.19.0"}, "wrong export kernel")
        need(meta["format"]["version"] == "3.1.0", "unrecognized export format")
        offset += len(line)
        for n, line in enumerate(src, 2):
            at = offset
            offset += len(line)
            r = decode(line)
            need(isinstance(r, dict), "not a JSON record")
            if "in" in r:
                need(r["in"] == len(names) and len(r) == 2, "bad name index")
                x = r["str"] if "str" in r else r["num"]
                c = x["str"] if "str" in r else x["i"]
                need(type(c) is (str if "str" in r else int), "malformed name")
                need(0 <= x["pre"] < len(names), "bad name parent")
                names.append(names[x["pre"]] + (c,))
                continue
            if "ie" in r:
                need(r["ie"] == total_e and len(r) == 2, "bad expression index")
                total_e += 1
                continue
            if "il" in r:
                need(r["il"] == total_l and len(r) == 2, "bad universe index")
                total_l += 1
                continue
            need(len(r) == 1, "unknown proof line")
            tag = next(iter(r))
            need(tag in ("def", "thm", "axiom", "quot", "inductive", "opaque"), "bad declaration")
            obj = r[tag]
            if tag in ("thm","def","opaque"):
                need(type(obj.get("value")) is int and 0<=obj["value"]<total_e,"invalid body")
                bodies+=1
            if tag=="inductive":
                for r in obj["recs"]:
                    rules+=len(r["rules"])
            entries = ([obj] if tag != "inductive" else
                       [a for k in ("types", "ctors", "recs") for a in obj[k]])
            for d in entries:
                name = names[d["name"]]
                need(name not in declared, "repeated declaration " + str(name))
                declared.add(name)
                if tag == "axiom":
                    axioms.append(".".join(name))
                    need(axioms[-1] in ALLOWED, "unapproved axiom " + axioms[-1])
                if name in labels:
                    need(tag == "thm", "expected a theorem for " + labels[name])
                    need(0 <= d["value"] < total_e and 0 <= d["type"] < total_e, "forward reference")
                    records[labels[name]] = dict(offset=at, line=n, length=len(line),
                                                 type=d["type"], value=d["value"], index=d["name"])
    need(set(axioms) == set(ALLOWED), "unexpected axiom inventory")
    need(set(records) == set(labels.values()), "missing proof target")
    need(offset == path.stat().st_size, "stream length changed")
    components = sorted(json.dumps(x,ensure_ascii=False,separators=(",",":")) for x in declared)
    inventory_hash = hashlib.sha256("\n".join(components).encode("utf-8")).hexdigest()
    return dict(closure=inventory_hash,declarations=len(declared), bodies=bodies, rules=rules, expressions=total_e, levels=total_l, names=len(names),
                records=records, axioms=sorted(axioms), size=offset, digest=sha(path))


def substitute(original, mutant, index, target, field="value"):
    """Substitute just one pointer. The proof and type tests are separate."""
    need(field in ("value", "type"), "unsupported mutation")
    old = original.read_bytes()
    rec = index["records"][target]
    donor = index["records"][DONOR]
    need(donor["line"] < rec["line"] and donor[field] != rec[field], "invalid donor proof")
    part = old[rec["offset"]:rec["offset"] + rec["length"]]
    rgx = list(re.finditer(rb'"' + field.encode("ascii") + rb'":([0-9]+)', part))
    need(len(rgx) == 1, "ambiguous pointer")
    a, b = rgx[0].span(1)
    need(int(part[a:b]) == rec[field], "wrong target pointer")
    begin, end = rec["offset"] + a, rec["offset"] + b
    with mutant.open("xb") as dest:
        dest.write(old[:begin])
        dest.write(str(donor[field]).encode("ascii"))
        dest.write(old[end:])
    # Read both files again and compare line by line, without using byte offsets.
    before = after = other = None
    with original.open("rb") as src, mutant.open("rb") as alt:
        for number, (p, q) in enumerate(zip(src, alt, strict=True), 1):
            if number == donor["line"]:
                other = decode(p)["thm"]
            if number == rec["line"]:
                need(p != q, "missing change")
                before, after = decode(p), decode(q)
            else:
                need(p == q, "unintended change at line " + str(number))
    need(before["thm"]["name"] == rec["index"], "wrong theorem")
    need(other["name"] == donor["index"], "donor name changed")
    before["thm"][field] = other[field]
    need(before == after, "more than one changed pointer")
    need(sha(original) == index["digest"], "original stream changed")
    return dict(target=target, field=field, donor=DONOR, line=rec["line"], type=rec["type"],
                old=rec[field], new=other[field], sha256=sha(mutant))


def run_kernel(checker, path, env):
    config = path.parent / "nanoda.json"
    emit(config, dict(export_file_path=path.name, use_stdin=False, permitted_axioms=ALLOWED,
                      unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                      print_success_message=True, pp_to_stdout=True))
    with (path.parent / "nanoda.log").open("xb") as dst:
        p = subprocess.run([str(checker), config.name], cwd=path.parent,
                           env=dict(env, RUST_BACKTRACE="0"), stdout=dst, stderr=subprocess.STDOUT)
    return p.returncode, (path.parent / "nanoda.log").read_text(encoding="utf-8", errors="replace")

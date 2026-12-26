# SPDX-License-Identifier: Apache-2.0
"""Audit the mathematical crosswalk. These tests pin human-readable readings.
They do not mechanize the semantics of English, TeX or the source literature."""
from pathlib import Path
import hashlib,json,re
from anchors import ROWS,nodes,markdown
from sources import verify_all
from offline import reviewed

LOCK="9ad63dfe3837a09e100d0ae06f6b319206ee19120b1330a70e4e876a7cc359e3"
FORMULAS={
  "model": "\\begin{aligned} C_j(x)&=\\{a\\in\\alphabet:f(x[j:a])\\ne f(x)\\},\\\\ D_f(x)&=\\sum_j |C_j(x)|,\\qquad s(f)=\\max_{x\\in X}D_f(x). \\end{aligned}",
  "universal": "n^{q-1}\\le q^{2s(f)+(q-2)}.",
  "lift": "s(f)\\le(q-1)(2k+3).",
  "attainable": "q^{2s(f)}\\le (nq^{10})^{q-1}.",
  "interval": "\\frac{d\\log_q n-(q-2)}2\\le s_q(n) \\le \\frac d2(\\log_q n+10).",
  "address": "r=p_0+2p_1+4p_2+8p_3 .",
  "risk": "|R(r,v)|\\le 2\\quad\\text{for all }r,v.",
  "round": "4(k+1)<n,\\qquad q^{4k}\\le nq^4 .",
  "budget": "N^{2d}\\le M_i^d q^{2s+q-2},\\qquad \\sum_i M_i\\le N^2 .",
  "branches": "\\begin{aligned} B_j&=\\{z_j:z\\in U_i,\\ z_{<j}=x_{<j}\\},\\\\ H_j&=C_j(x)\\cup C_j(y). \\end{aligned}",
  "mass": "W(x)=\\prod_j t_j,\\qquad M_i=\\sum_{x\\in U_i}W(x).",
  "slot": "b_j+t_j+h_j\\ge 2q,\\qquad q^{2d}\\le (b_jt_j)^d q^{h_j}.",
  "digit": "q^{b-1}\\le b^{q-1}.",
  "prefix": "W(x)\\prod_j b_j\\le M_i .",
  "exclude": "z_j=a,\\quad z_\\ell=u_\\ell \\quad\\text{for all }\\ell<j\\text{ with }\\ell\\ne i.",
  "swap": "\\begin{aligned} f(KJx)&=f(Jx)=f(y),\\\\ f(JKy)&=f(Ky)=f(x). \\end{aligned}",
  "binary": "4^s/256\\le B(s)\\le 4^s ."
}
LABELS={"thm:main":"1","tab:gate":"1","lem:slot":"1","lem:prefix":"2","lem:exclude":"3","lem:owner":"4"}
LABELS.update({"eq:"+key:str(i+1) for i,key in enumerate(FORMULAS)})
BIB={
 "simon":("Hans-Ulrich Simon","439--444","1983","10.1007/3-540-12689-9_124","158"),
 "wegener":("Ingo Wegener","Information and Control","67","212--222","1985","10.1016/S0019-9958(85)80036-X"),
 "wellens":("Jake Wellens","Discrete Analysis","2022","10.19086/da.57741"),
 "krotov":("Denis S. Krotov","Low-degree colorings without non-essential arguments","2412.04461v2","2026"),
 "pv":("Pr","Vihrovs","functions with minimal spectral sensitivity","2412.16088v2","2025"),
 "binary":("Arnav Sinha","Counting relevant coordinates by sensitivity","wellens-sensitivity/tree/v1.0.0","2026")
}
# Independent companion to the three assignments in Statements.lean.
HEAD={
 "universal":("""theorem universal (hq : 2 ≤ q) (f : Word (Fin n) q → Y) (hf : essential f) :
   n^(q-1) ≤ q^(2*sensitivity f+(q-2))""", "n^(q−1) ≤ q^(2 s(f) + (q−2))",r"For \(n\ge0\), every essential map on \(X\) into any set of colors satisfies"),
 "lift":("""theorem lift (hq : 2 ≤ q) (hm : 1 ≤ m) (hc : m ≤ q^(4*k)) :
   ∃ f : Word (Fin (4*(k+1)+m)) q → Bool, Function.Surjective f ∧ essential f ∧
   sensitivity f ≤ (q-1)*(2*k+3)""", "s(f) ≤ (q−1)(2k+3)",
   r"Let \(k\ge0\) and \(1\le m\le q^{4k}\) be integers. In dimension \(n=4(k+1)+m\), there exists an essential map onto \(\{0,1\}\) with"),
 "attainable":("""theorem attainable {n q : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
   ∃ f : Word (Fin n) q → Bool, Function.Surjective f ∧ essential f ∧
   q^(2*sensitivity f) ≤ (n*q^10)^(q-1)""","q^(2 s(f)) ≤ (n q^10)^(q−1)",
   r"For \(n\ge1\), there exists an essential map onto \(\{0,1\}\) satisfying")}
TERM={
 "universal":"n^(q-1) ≤ q^(2*sensitivity f+(q-2))",
 "lift":"sensitivity f ≤ (q-1)*(2*k+3)",
 "attainable":"q^(2*sensitivity f) ≤ (n*q^10)^(q-1)"
}
MODEL=["abbrev Word (ι : Type) (q : ℕ) := ι → Fin q",
       "Function.update x i a", "∀ i : ι, ∃ (x : Word ι q) (a : Fin q), f (put x i a) ≠ f x",
       "univ.filter fun v => f (put x v.1 v.2) ≠ f x","(changes f x).card","peak univ (degreeAt f)"]
TABLE=[["0","1","2","3","4","5","6","7"],[r"\(v\)","0","0","0","1","0","1","0"],
       list("22202221"),["8","9","10","11","12","13","14","15"],list("11001110"),list("22210222")]

def need(ok,msg):
    if not ok: raise ValueError(msg)

def flat(txt):
    return " ".join(txt.split())

def read(file):
    return file.read_text(encoding="utf8")

ASSIGNMENTS=r"""example : ∀ {n q : ℕ} {Y : Type u} [DecidableEq Y], 2 ≤ q →
    ∀ f : (Fin n → Fin q) → Y, essential f →
      n^(q-1) ≤ q^(2*sensitivity f+(q-2)) := @Hamming.universal
example : ∀ {k m q : ℕ}, 2 ≤ q → 1 ≤ m → m ≤ q^(4*k) →
    ∃ f : (Fin (4*(k+1)+m) → Fin q) → Bool, Function.Surjective f ∧ essential f ∧
      sensitivity f ≤ (q-1)*(2*k+3) := @Hamming.lift
example : ∀ {n q : ℕ}, 2 ≤ q → 1 ≤ n →
    ∃ f : (Fin n → Fin q) → Bool, Function.Surjective f ∧ essential f ∧
      q^(2*sensitivity f) ≤ (n*q^10)^(q-1) := @Hamming.attainable"""
REVIEWED={
 "model":"9307c2bad1394237aa5cf36fc49f2040cbe02f431a8e91af11e1ee19aa7618e5",
 "universal":"0cfaf4a179eff708b59489b4cbef859efbb1d6de9b8d7cf51a906167df20c2fb",
 "lift":"8004e5d0830d9545a75de3a56adc6ffe4c32515f35f06d1a0f9419f93c561d3c",
 "attainable":"9a4db4820a7af23eb12e554f3919c65d7570a7821e419b1a36f1e4695276b0ed",
 "statements":"5ed2e3c52dc9e25a5d39b437f316a60424a52930bbe707be1bc693a52fc3165d"}
def compare(body,lean,lock,claims,bib,model):
    seq=re.findall(r"\\begin\{equation\}\\label\{eq:([a-z]+)\}(.*?)\\end\{equation\}",body,re.S)
    need([k for k,v in seq]==list(FORMULAS),"formula labels")
    for key,v in seq:
        need(flat(v)==FORMULAS[key],"formula "+key)
    need(body.count(r"\begin{theorem}")==body.count(r"\end{theorem}")==1,"theorem count")
    theorem=flat(body.split(r"\begin{theorem}")[1].split(r"\end{theorem}")[0])
    need(r"For every integer \(q\ge 2\)" in theorem,"alphabet")
    for name,(decl,literal,words) in HEAD.items():
        need(words+r" \begin{equation}\label{eq:"+name+"}" in theorem,"claim "+name)
        need(flat(decl)+" := by" in flat(lean[name]),"Lean "+name)
        need(TERM[name]+" := @Hamming."+name in flat(claims),"assignment "+name)
        need("**Hamming."+name+".**" in lock and literal in lock,"lock "+name)
    need(all(x in flat(model) for x in MODEL),"Hamming model")
    need(claims.count("example :")==3 and flat(claims[claims.index("example :"):])==flat(ASSIGNMENTS),
         "quantified statements")
    for key,source in dict(lean,model=model,statements=claims).items():
        need(hashlib.sha256(source.encode()).hexdigest()==REVIEWED[key],"reviewed source "+key)
    need('all words Fin n → Fin q' in lock and '1 ≤ m ≤ q^(4k)' in lock and
         'n = 4(k+1)+m' in lock and 'essential' in lock,"lock scope")
    need(r"every coordinate is essential." in flat(body) and
         r"\(f(x[i:a])\ne f(x)\)" in flat(body) and "Each changed neighbor occurs once." in flat(body),"domain")
    tab=body.split(r"\begin{tabular}")[1].split(r"\end{tabular}")[0]
    entries=[[c.strip() for c in s.strip().removesuffix(r"\\").split("&")[1:]] for s in tab.splitlines() if "&" in s]
    need(entries==TABLE,"four-flag table")
    refs=re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]*)\}",body)
    db=re.findall(r"@\w+\{(\w+),(.*?)(?:\n\})",bib,re.S)
    need(set(refs)==set(BIB) and len(db)==len(BIB) and set(dict(db))==set(BIB),"reference list")
    for key,record in db:
        need(all(x in record for x in BIB[key]),"bibliography "+key)
    need(r"\cite[Sec.~3, Th.~3]{krotov}" in body,"literature target")
    need(len(set(re.findall(r"\\label\{([^}]+)\}",body)))==body.count(r"\label{"),"duplicate labels")
    labels={row[0] for row in ROWS}
    need(len(ROWS)==len(labels) and all("eq:"+k in labels for k in FORMULAS),"map coverage")

def corruption_tests(args):
    body,lean,lock,claims,bib,model=args
    failures=[]
    def must_fail(label,**altered):
        change=dict(zip(("body","lean","lock","claims","bib","model"),args,strict=True))
        change.update(altered)
        try: compare(**change)
        except ValueError as err:
            need(str(err)==label,"unrelated rejection "+str(err))
            failures.append(label)
        else:raise ValueError("mutation accepted "+label)
    for name in HEAD:
        target=r"\label{eq:"+name+"}"
        must_fail("formula "+name,body=body.replace(target,target+"0+",1))
        word={"lift":r"1\le m","universal":"every essential map","attainable":r"n\ge1\), there exists"}[name]
        bad={"lift":r"0\le m","universal":"some essential map","attainable":r"n\ge0\), there exists"}[name]
        must_fail("claim "+name,body=body.replace(word,bad,1))
        changed=TERM[name].replace("≤","≥")
        must_fail("Lean "+name,lean=dict(lean,**{name:lean[name].replace(TERM[name],changed)}))
        must_fail("assignment "+name,claims=claims.replace(TERM[name],changed))
        must_fail("lock "+name,lock=lock.replace(HEAD[name][1],"0 ≤ 0"))
    must_fail("Hamming model",model=model.replace(MODEL[-1],"0"))
    must_fail("reviewed source model",model=model.replace(MODEL[-1],"0 -- "+MODEL[-1]))
    for before,after in [("4*(k+1)+m","4*(k+1)+1"),("Function.Surjective f ∧ ",""),
                         ("1 ≤ n →","2 ≤ n →"),("1 ≤ m →","0 ≤ m →"),("m ≤ q^(4*k)","m ≤ q^(5*k)"),
                         ("essential f →","True →"),("2 ≤ q →","3 ≤ q →"),("Type u","Bool")]:
        must_fail("quantified statements",claims=claims.replace(before,after,1))
    must_fail("four-flag table",body=body.replace(r"\(v\) & 0 & 0 & 0",r"\(v\) & 1 & 0 & 0"))
    must_fail("bibliography krotov",bib=bib.replace("2412.04461v2","2412.04461v1"))
    must_fail("literature target",body=body.replace("Th.~3]{krotov}","Th.~2]{krotov}"))
    return failures

def check_aux(p):
    data=read(p)
    for tag,number in LABELS.items():
        pattern=r"\\newlabel\{"+re.escape(tag)+r"\}\{\{([^}]*)\}"
        found=re.findall(pattern,data)
        if tag=="tab:gate" and found==["I"]: continue
        need(found==[number],"rendered label "+tag+" "+repr(found))

def inputs(root):
    reviewed(root/"lean")
    src=root/"lean/Hamming"
    return (read(root/"paper/body.tex"),{k:read(src/(k.title()+".lean")) for k in HEAD},
            read(root/"THEOREM.lock.md"),read(root/"verification/Statements.lean"),read(root/"paper/references.bib"),
            read(src/"Model.lean"))

def inspect(root,literature):
    args=inputs(root)
    compare(*args)
    rejected=corruption_tests(args)
    need(hashlib.sha256((root/"THEOREM.lock.md").read_bytes()).hexdigest()==LOCK,"lock file changed")
    need(markdown(root)==read(root/"PROOF_MAP.md"),"claim map changed")
    sites={site for _,_,_,_,names in ROWS for site in nodes(root,names)}
    npdf,anchors,damaged=verify_all(literature)
    return (f"G5 pdf_sources={npdf} primary_anchors={anchors} references={len(BIB)} equations={len(FORMULAS)} "
            f"map_rows={len(ROWS)} source_sites={len(sites)} fidelity_rejections={len(rejected)} pdf_rejections={damaged}")

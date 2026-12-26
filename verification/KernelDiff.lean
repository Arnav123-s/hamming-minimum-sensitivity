-- SPDX-License-Identifier: Apache-2.0
import Lean

/-!
Independent reader for the exported stream. Reconstruct kernel expressions from the
file, then compare them against a fresh import of the compiled modules. No output or
code from the exporter is used to read the Lean environment.
-/

open Lean

namespace Comparison

abbrev Check := Except String

def demand (test : Bool) (message : String) : Check Unit :=
  if test then pure () else throw message

def value (j : Json) (k : String) := j.getObjVal? k
def number (j : Json) (k : String) : Check Nat := do (← value j k).getNat?
def things (j : Json) (k : String) : Check (Array Json) := do (← value j k).getArr?
def truth (j : Json) (k : String) : Check Bool := do (← value j k).getBool?
def text (j : Json) (k : String) : Check String := do (← value j k).getStr?

def readAt (a : Array α) (id : Nat) : Check α :=
  if h : id < a.size then pure a[id] else throw s!"invalid reference {id} in table of size {a.size}"

def readRef (a : Array α) (j : Json) (k : String) : Check α := do readAt a (← number j k)
def readList (a : Array α) (j : Json) (k : String) : Check (List α) := do
  (← things j k).toList.mapM fun item => do readAt a (← item.getNat?)

structure Tables where
  ns : Array Name := #[Name.anonymous]
  ls : Array Level := #[Level.zero]
  es : Array Expr := #[]
  seen : NameHashSet := {}
  bodies : Nat := 0
  rules : Nat := 0

def readName (s : Tables) (row : Json) : Check Name := do
  if let .ok j := value row "num" then
    return .num (← readRef s.ns j "pre") (← number j "i")
  let j ← value row "str"
  return .str (← readRef s.ns j "pre") (← text j "str")

def readLevel (s : Tables) (row : Json) : Check Level := do
  if let .ok k := number row "param" then return .param (← readAt s.ns k)
  if let .ok k := number row "succ" then return .succ (← readAt s.ls k)
  if let .ok [a,b] := readList s.ls row "imax" then return .imax a b
  if let .ok [a,b] := readList s.ls row "max" then return .max a b
  throw "unknown universe"

def binder (j : Json) : Check BinderInfo := do
  match ← text j "binderInfo" with
  | "default" => return .default
  | "implicit" => return .implicit
  | "strictImplicit" => return .strictImplicit
  | "instImplicit" => return .instImplicit
  | _ => throw "unknown binder"

def readExpr (s : Tables) (row : Json) : Check Expr := do
  if let .ok j := value row "app" then
    return .app (← readRef s.es j "fn") (← readRef s.es j "arg")
  if let .ok j := value row "const" then
    return .const (← readRef s.ns j "name") (← readList s.ls j "us")
  if let .ok k := number row "bvar" then return .bvar k
  if let .ok k := number row "sort" then return .sort (← readAt s.ls k)
  if let .ok j := value row "lam" then
    return .lam (← readRef s.ns j "name") (← readRef s.es j "type")
      (← readRef s.es j "body") (← binder j)
  if let .ok j := value row "forallE" then
    return .forallE (← readRef s.ns j "name") (← readRef s.es j "type")
      (← readRef s.es j "body") (← binder j)
  if let .ok j := value row "letE" then
    demand (!(← truth j "nondep")) "unexpected let hint"
    return .letE (← readRef s.ns j "name") (← readRef s.es j "type")
      (← readRef s.es j "value") (← readRef s.es j "body") false
  if let .ok j := value row "proj" then
    return .proj (← readRef s.ns j "typeName") (← number j "idx") (← readRef s.es j "struct")
  if let .ok v := text row "natVal" then
    let some k := v.toNat? | throw "bad number"
    return .lit (.natVal k)
  if let .ok v := text row "strVal" then return .lit (.strVal v)
  throw "unknown expression"

/-- Strip elaborator metadata and the local let optimization hint. This does
    not evaluate expressions, unfold constants, or use proof irrelevance. -/
partial def logical (e : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
  if let some v := (← get)[e]? then return v
  let r : Expr ← match e with
    | .mdata _ a => logical a
    | .app a b => pure <| .app (← logical a) (← logical b)
    | .forallE k a b bi => pure <| .forallE k (← logical a) (← logical b) bi
    | .lam k a b bi => pure <| .lam k (← logical a) (← logical b) bi
    | .letE k a b c _ => pure <| .letE k (← logical a) (← logical b) (← logical c) false
    | .proj k i a => pure <| .proj k i (← logical a)
    | _ => pure e
  modify (·.insert e r)
  return r

def compareTree (s : Tables) (j : Json) (key : String) (e : Expr) (n : Name) : Check Unit := do
  let actual ← readRef s.es j key
  let expected := (logical e).run' {}
  demand (Expr.eqv expected actual) s!"term mismatch at {n}, {key}"

def matchOne (env : Environment) (s : Tables) (tag : String) (j : Json) : Check Tables := do
  let n ← readRef s.ns j "name"
  demand (!s.seen.contains n) s!"repeated declaration {n}"
  let some d := env.find? n | throw s!"missing declaration {n}"
  demand (!d.isUnsafe && !d.isPartial) s!"nonlogical dependency {n}"
  demand (d.levelParams == (← readList s.ns j "levelParams")) s!"universe parameter mismatch at {n}"
  compareTree s j "type" d.type n
  let mut bodies := s.bodies
  let mut rules := s.rules
  let family := fun (a : List Name) => do
    demand (a == (← readList s.ns j "all")) s!"family mismatch at {n}"
  match d, tag with
  | .thmInfo v, "thm" =>
    family v.all
    compareTree s j "value" v.value n
    bodies := bodies + 1
  | .defnInfo v, "def" =>
    family v.all
    compareTree s j "value" v.value n
    bodies := bodies + 1
    demand ((← text j "safety") == "safe") s!"unsafe export {n}"
    match v.hints with
    | .abbrev => demand ((← text j "hints") == "abbrev") s!"bad hints at {n}"
    | .opaque => demand ((← text j "hints") == "opaque") s!"bad hints at {n}"
    | .regular h => demand ((← number (← value j "hints") "regular") == h.toNat) s!"bad height at {n}"
  | .opaqueInfo v, "opaque" =>
    family v.all
    compareTree s j "value" v.value n
    bodies := bodies + 1
  | .axiomInfo _, "axiom" =>
    demand ([`propext, `Classical.choice, `Quot.sound].contains n) s!"unexpected axiom {n}"
  | .quotInfo v, "quot" =>
    let expected := match v.kind with
      | .type => "type"
      | .ctor => "ctor"
      | .lift => "lift"
      | .ind => "ind"
    demand ((← text j "kind") == expected) s!"quotient mismatch at {n}"
  | .inductInfo v, "types" =>
    family v.all
    demand (v.ctors == (← readList s.ns j "ctors") &&
      v.numParams == (← number j "numParams") && v.numIndices == (← number j "numIndices") &&
      v.numNested == (← number j "numNested") && v.isRec == (← truth j "isRec") &&
      v.isReflexive == (← truth j "isReflexive")) s!"inductive mismatch at {n}"
  | .ctorInfo v, "ctors" =>
    demand (v.induct == (← readRef s.ns j "induct") && v.cidx == (← number j "cidx") &&
      v.numParams == (← number j "numParams") && v.numFields == (← number j "numFields"))
      s!"constructor mismatch at {n}"
  | .recInfo v, "recs" =>
    family v.all
    demand (v.numParams == (← number j "numParams") && v.numIndices == (← number j "numIndices") &&
      v.numMotives == (← number j "numMotives") && v.numMinors == (← number j "numMinors") &&
      v.k == (← truth j "k")) s!"recursor mismatch at {n}"
    let rs ← things j "rules"
    demand (rs.size == v.rules.length) s!"number of rules at {n}"
    for a in rs, b in v.rules do
      demand (b.ctor == (← readRef s.ns a "ctor") && b.nfields == (← number a "nfields"))
        s!"rule mismatch at {n}"
      compareTree s a "rhs" b.rhs n
      rules := rules + 1
  | _, _ => throw s!"wrong declaration kind {tag} at {n}"
  if ["axiom","opaque","types","ctors","recs"].contains tag then
    demand (!(← truth j "isUnsafe")) s!"unsafe flag at {n}"
  return {s with seen := s.seen.insert n, bodies, rules}

def accept (env : Environment) (s : Tables) (row : Json) : Check Tables := do
  if let .ok i := number row "ie" then
    demand (i == s.es.size) "expression out of sequence"
    let e ← readExpr s row
    return {s with es := s.es.push e}
  if let .ok i := number row "in" then
    demand (i == s.ns.size) "name out of sequence"
    let k ← readName s row
    return {s with ns := s.ns.push k}
  if let .ok i := number row "il" then
    demand (i == s.ls.size) "universe out of sequence"
    let l ← readLevel s row
    return {s with ls := s.ls.push l}
  if let .ok j := value row "inductive" then
    let mut t := s
    for k in ["types","ctors","recs"] do
      for item in ← things j k do
        t ← matchOne env t k item
    return t
  for k in ["axiom","thm","def","opaque","quot"] do
    if let .ok j := value row k then return ← matchOne env s k j
  throw "unrecognized declaration"

end Comparison

open Comparison

def main (args : List String) : IO Unit := do
  let path :: ms := args | throw (IO.userError "expected proof file and module names")
  if ms.isEmpty then throw (IO.userError "no modules requested")
  initSearchPath (← findSysroot)
  let env ← importModules ((ms.map fun m => ({module := m.toName} : Import)).toArray) {}
    (trustLevel := 0) (loadExts := false)
  let f ← IO.FS.Handle.mk path .read
  let head ← IO.ofExcept (Json.parse (← f.getLine))
  let lean ← IO.ofExcept do value (← value head "meta") "lean"
  unless (← IO.ofExcept (text lean "githash")) == Lean.githash do
    throw (IO.userError "inconsistent Lean version")
  let mut t : Tables := {}
  let mut line := 1
  repeat
    let raw ← f.getLine
    if raw.isEmpty then break
    line := line + 1
    match (Json.parse raw).bind (accept env t) with
    | .error e => throw (IO.userError s!"line {line} {e}")
    | .ok u => t := u
  let mut roots := 0
  let mut helpers := 0
  for m in ms do
    let some i := env.getModuleIdx? m.toName | throw (IO.userError s!"missing module {m}")
    for c in env.header.moduleData[i]!.constants do
      if c.isUnsafe || c.isPartial then
        helpers := helpers + 1
      else
        unless t.seen.contains c.name do throw (IO.userError s!"omitted local declaration {c.name}")
        roots := roots + 1
  IO.println s!"MATCH {t.seen.toList.length} types {t.bodies} bodies {t.rules} rules {roots} roots {helpers} helpers {t.es.size} expressions"

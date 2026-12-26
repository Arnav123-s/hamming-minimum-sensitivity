-- SPDX-License-Identifier: Apache-2.0
import Hamming.Enumerate

/-! Addition on residues, implemented directly modulo q. -/

namespace Hamming.Switch
open Finset

variable {q : ℕ}

noncomputable def plus (a b : Fin q) : Fin q := a+b

theorem plus_comm (a b : Fin q) : plus a b = plus b a := by
  apply Fin.ext
  change (a.val+b.val)%q = (b.val+a.val)%q
  rw [Nat.add_comm]

theorem plus_assoc (a b c : Fin q) : plus (plus a b) c = plus a (plus b c) := by
  apply Fin.ext
  change ((a.val+b.val)%q+c.val)%q = (a.val+(b.val+c.val)%q)%q
  rw [Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]

local instance : Std.Commutative (@plus q) := ⟨plus_comm⟩
local instance : Std.Associative (@plus q) := ⟨plus_assoc⟩

variable [NeZero q]

noncomputable def balance (a : Fin q) : Fin q :=
  ⟨(q-a.val)%q,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne _))⟩

theorem plus_zero (a : Fin q) : plus a 0 = a := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt a.isLt

theorem plus_balance (a : Fin q) : plus (balance a) a = 0 := by
  apply Fin.ext
  change ((q-a.val)%q+a.val)%q = 0
  rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]

theorem cancel {a b c : Fin q} (h : plus a c = plus b c) : a = b := by
  have e := congrArg (fun z => plus z (balance c)) h
  change plus (plus a c) (balance c) = plus (plus b c) (balance c) at e
  rwa [plus_assoc, plus_assoc, plus_comm c, plus_balance, plus_zero, plus_zero] at e

variable {ι : Type}

noncomputable def residue (s : Finset ι) (f : ι → Fin q) := s.fold plus 0 f

theorem residue_eq {f g : ι → Fin q} {s : Finset ι} (h : ∀ i ∈ s, f i = g i) :
    residue s f = residue s g := fold_congr h

theorem all_equal_zero (s : Finset ι) : residue s (fun _ => (0 : Fin q)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    unfold residue at *
    rw [fold_insert ha, ih, plus_zero]

variable [DecidableEq ι] [Fintype ι]

theorem split_residue (r : ι) (f : ι → Fin q) :
    residue univ f = plus (f r) (residue (omitOne univ r) f) := by
  have he : insert r (omitOne univ r) = univ := by
    apply eq_univ_of_forall
    intro i
    by_cases h : i = r
    · exact mem_insert.2 (.inl h)
    exact mem_insert.2 (.inr (mem_filter.2 ⟨mem_univ _,h⟩))
  have hn : r ∉ omitOne univ r := fun h => (mem_filter.1 h).2 rfl
  calc
    _ = residue (insert r (omitOne univ r)) f := congrArg (fun s => residue s f) he.symm
    _ = _ := fold_insert hn

theorem opt_residue (f : Option ι → Fin q) :
    residue univ f = plus (f none) (residue univ (fun i => f (some i))) := by
  let e : ι ↪ Option ι := ⟨some,fun _ _ h => Option.some.inj h⟩
  have hn : none ∉ univ.map e := by
    intro h
    obtain ⟨i,_,h'⟩ := mem_map.1 h
    exact Option.noConfusion h'
  change (insert none (univ.map e)).fold plus 0 f = _
  rw [fold_insert hn,fold_map]
  rfl

end Hamming.Switch

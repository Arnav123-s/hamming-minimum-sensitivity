-- SPDX-License-Identifier: Apache-2.0
import Hamming.Gate
import Hamming.Cyclic

/-! Four blocks of control symbols. In each block the extra coordinate
indexed by none balances the cyclic sum of the remaining coordinates. -/

namespace Hamming.Switch
open Finset

abbrev Control (k : ℕ) := Fin 4 × Option (Fin k)
abbrev Slot (k m : ℕ) := Control k ⊕ Fin m
abbrev Address (k q : ℕ) := Word (Fin 4 × Fin k) q

variable {k m q : ℕ}

noncomputable def address (x : Word (Slot k m) q) : Address k q :=
  fun t => x (Sum.inl (t.1,some t.2))

variable [NeZero q]

noncomputable def checkSum (x : Word (Slot k m) q) (j : Fin 4) : Fin q :=
  residue univ (fun r : Option (Fin k) => x (Sum.inl (j,r)))

noncomputable def flags (x : Word (Slot k m) q) : Pattern :=
  fun j => decide (checkSum x j ≠ 0)

noncomputable def datum (d : Address k q → Fin m) (x : Word (Slot k m) q) : Bool :=
  decide (x (Sum.inr (d (address x))) = 0)

noncomputable def paint (d : Address k q → Fin m) (x : Word (Slot k m) q) : Bool :=
  gate (flags x) (datum d x)

noncomputable def base (A : Address k q) (v : Fin q) : Word (Slot k m) q :=
  Sum.elim (fun p => Option.elim p.2 (balance (residue univ fun r => A (p.1,r)))
    (fun r => A (p.1,r))) (fun _ => v)

theorem address_base (A : Address k q) (v : Fin q) :
    address (base (m := m) A v) = A := rfl

theorem zero_base (A : Address k q) (v : Fin q) (j : Fin 4) :
    checkSum (base (m := m) A v) j = 0 := by
  rw [checkSum, opt_residue]
  exact plus_balance _

theorem flags_base (A : Address k q) (v : Fin q) :
    flags (base (m := m) A v) = blank := by
  funext j
  simp [flags, blank, zero_base]

theorem paint_base (d : Address k q → Fin m) (A : Address k q) (v : Fin q) :
    paint d (base A v) = decide (v = 0) := by
  rw [paint,flags_base,gate_data]
  rfl

variable (x : Word (Slot k m) q)

omit [NeZero q] in
theorem data_address (i : Fin m) (v : Fin q) :
    address (put x (Sum.inr i) v) = address x := by
  funext t
  exact put_of_ne _ (by simp) _

theorem data_flags (i : Fin m) (v : Fin q) :
    flags (put x (Sum.inr i) v) = flags x := by
  funext j
  simp [flags, checkSum, put_of_ne]

theorem control_sum (j : Fin 4) (r : Option (Fin k)) (v : Fin q)
    (hv : v ≠ x (Sum.inl (j,r))) :
    checkSum (put x (Sum.inl (j,r)) v) j ≠ checkSum x j := by
  intro h
  unfold checkSum at h
  rw [split_residue r, split_residue r (fun t => x (Sum.inl (j,t))), put_self] at h
  have he : residue (omitOne univ r) (fun t => put x (Sum.inl (j,r)) v (Sum.inl (j,t))) =
      residue (omitOne univ r) (fun t => x (Sum.inl (j,t))) := by
    refine residue_eq fun t ht => put_of_ne _ ?_ _
    simp [(mem_filter.1 ht).2]
  rw [he] at h
  exact hv (cancel h)

theorem control_flags (j : Fin 4) (r : Option (Fin k)) (v : Fin q) :
    flags (put x (Sum.inl (j,r)) v) =
      Function.update (flags x) j (flags (put x (Sum.inl (j,r)) v) j) := by
  funext i
  by_cases hi : i = j
  · subst i; simp
  rw [Function.update_of_ne hi]
  simp [flags, checkSum, put_of_ne, hi]

theorem leaves_blank (j : Fin 4) (r : Option (Fin k)) (v : Fin q)
    (hv : v ≠ x (Sum.inl (j,r))) (hx : flags x = blank) :
    flags (put x (Sum.inl (j,r)) v) = Function.update blank j true := by
  have he : checkSum x j = 0 := by
    simpa [flags, blank] using congrFun hx j
  have hm := control_sum x j r v hv
  rw [he] at hm
  rw [control_flags, hx]
  simp [flags, hm]

end Hamming.Switch

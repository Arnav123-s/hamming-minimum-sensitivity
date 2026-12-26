-- SPDX-License-Identifier: Apache-2.0
import Hamming.Capacity

/-! The universal bound. A least-mass label connects the lower bound
from the prefix tree to the global injection. All arithmetic is integral. -/

namespace Hamming
open Finset

variable {n q : ℕ} {Y : Type*} [DecidableEq Y]

private theorem mass_bound {f : Word (Fin n) q → Y} {L R : Word (Fin n) q}
    {i : Fin n} (hq : 2 ≤ q) (hu : (roots f L R i).Nonempty) :
    (q^n * q^n)^(q-1) ≤ (mass f L R i)^(q-1) * q^(2*sensitivity f+(q-2)) := by
  obtain ⟨x,hx,hl⟩ := prefix_cost hu (fun u => (tickets f L R i u).card)
  have h := times_le (s := univ) (fun j _ => per_slot hq hx j)
  rw [times_const, count_fin, ← Nat.pow_mul,
      Nat.mul_comm (2*(q-1)) n, Nat.pow_mul, Nat.pow_mul, Nat.pow_two,
      times_mul, times_pow, times_mul, times_exp] at h
  rw [tickets, count_box] at hl
  exact Nat.le_trans h (Nat.mul_le_mul (Nat.pow_le_pow_left hl _)
    (Nat.pow_le_pow_right (Nat.le_trans (by decide +kernel : 1 ≤ 2) hq) (charge_bound f R i x)))

private theorem pick_symbols (f : Word (Fin n) q → Y) (hf : essential f) :
    ∃ L R, ∀ i, (roots f L R i).Nonempty := by
  let x := fun i => (hf i).choose
  let a := fun i => (hf i).choose_spec.choose
  refine ⟨fun i => x i i, a, fun i => ⟨x i, mem_roots.2 ⟨rfl, ?_⟩⟩⟩
  exact (hf i).choose_spec.choose_spec

theorem universal (hq : 2 ≤ q) (f : Word (Fin n) q → Y) (hf : essential f) :
    n^(q-1) ≤ q^(2*sensitivity f+(q-2)) := by
  by_cases hn : n = 0
  · subst n
    rw [Nat.zero_pow (show 0 < q-1 from Nat.sub_pos_of_lt hq)]
    exact Nat.zero_le _
  obtain ⟨L,R,h⟩ := pick_symbols f hf
  obtain ⟨i,_,hmin⟩ := pick_min (s := univ) (mass f L R)
    ⟨⟨0,Nat.pos_of_ne_zero hn⟩,mem_univ _⟩
  have hl : n * mass f L R i ≤ q^n * q^n := by
    have h' := Nat.le_trans (tally_le hmin) (capacity f L R)
    rwa [tally_const, count_fin] at h'
  have hp : 0 < q^n := Nat.pow_pos (Nat.le_trans (by decide +kernel : 1 ≤ 2) hq)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (q^n*q^n)^(q-1) from Nat.pow_pos (Nat.mul_pos hp hp))
  calc
    _ ≤ n^(q-1) * (mass f L R i ^ (q-1) * q^(2*sensitivity f+(q-2))) :=
      Nat.mul_le_mul_left _ (mass_bound hq (h i))
    _ = q^(2*sensitivity f+(q-2)) * (n * mass f L R i)^(q-1) := by
      rw [← Nat.mul_assoc, ← Nat.mul_pow, Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)

end Hamming

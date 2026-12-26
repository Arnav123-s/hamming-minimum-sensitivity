-- SPDX-License-Identifier: Apache-2.0
import Hamming.Threshold
import Hamming.Lift
import Hamming.Sizes

/-! The upper bound for every positive dimension, including all gaps
between the capacities of consecutive address sizes. -/

namespace Hamming

theorem attainable {n q : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    ∃ f : Word (Fin n) q → Bool, Function.Surjective f ∧ essential f ∧
      q^(2*sensitivity f) ≤ (n*q^10)^(q-1) := by
  have hp : 1 ≤ q := Nat.le_trans (by decide +kernel : 1 ≤ 2) hq
  by_cases h : n ≤ 8
  · letI : NeZero q := ⟨Nat.ne_of_gt hp⟩
    let w : Fin q := ⟨1,hq⟩
    have hw : w ≠ 0 := by intro e; have := congrArg Fin.val e; simp [w] at this
    have he := majority_essential (n := n) w hw
    refine ⟨majority, both_values ⟨0, hn⟩ he, he, ?_⟩
    calc
      _ ≤ q^(2*((q-1)*5)) := Nat.pow_le_pow_right hp
          (Nat.mul_le_mul_left _ (majority_bound h))
      _ = (q^10)^(q-1) := by
        rw [← Nat.pow_mul, Nat.mul_comm (q-1) 5, ← Nat.mul_assoc]
      _ ≤ _ := Nat.pow_le_pow_left (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (q^10) hn) _
  obtain ⟨k,_,hlo,hhi,hc⟩ := pick_size hq (show 9 ≤ n from Nat.lt_of_not_ge h)
  let m := n - 4*(k+1)
  have hm : 1 ≤ m := Nat.sub_pos_of_lt hlo
  have hcap : m ≤ q^(4*k) := Nat.sub_le_iff_le_add.2 (Nat.le_trans hhi (Nat.le_of_eq (Nat.add_comm _ _)))
  have hn' : 4*(k+1)+m = n := Nat.add_sub_of_le (Nat.le_of_lt hlo)
  have ex := lift hq hm hcap
  rw [hn'] at ex
  obtain ⟨f,ho,he,hs⟩ := ex
  exact ⟨f,ho,he,round_size hq hc hs⟩

end Hamming

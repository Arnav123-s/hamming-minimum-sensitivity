-- SPDX-License-Identifier: Apache-2.0
import Hamming.Folds

/-! The extra factor q^4 accounts for rounding to whole control blocks. -/

namespace Hamming
variable {q n k s : ℕ}

theorem pick_size (hq : 2 ≤ q) (hn : 9 ≤ n) :
    ∃ k, 1 ≤ k ∧ 4*(k+1) < n ∧ n ≤ 4*(k+1) + q^(4*k) ∧ q^(4*k) ≤ n*q^4 := by
  have hp : 1 ≤ q := Nat.le_trans (by decide +kernel : 1 ≤ 2) hq
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨1, by decide +kernel, by decide +kernel, ?_, ?_⟩
    · exact Nat.add_le_add_left (Nat.pow_pos hp : 1 ≤ q^(4*1)) 8
    rw [Nat.mul_one]
    exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right _ (by decide +kernel : 1 ≤ 9))
  | succ n _ ih =>
    obtain ⟨k,hk,hlo,hhi,hc⟩ := ih
    by_cases hs : n+1 ≤ 4*(k+1) + q^(4*k)
    · exact ⟨k,hk,Nat.lt_succ_of_lt hlo,hs, Nat.le_trans hc (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
    have he : n = 4*(k+1) + q^(4*k) :=
      Nat.le_antisymm hhi (Nat.le_of_lt_succ (Nat.lt_of_not_ge hs))
    have hz : 4 ≤ q^(4*k) := by
      calc
        4 ≤ 2^4 := by decide +kernel
        _ ≤ q^4 := Nat.pow_le_pow_left hq _
        _ ≤ _ := Nat.pow_le_pow_right hp (Nat.le_trans (Nat.le_of_eq (Nat.mul_one 4).symm)
          (Nat.mul_le_mul_left _ hk))
    have hh : q^(4*k) ≤ q^(4*(k+1)) :=
      Nat.pow_le_pow_right hp (Nat.mul_le_mul_left 4 (Nat.le_succ _))
    refine ⟨k+1,Nat.succ_pos _, ?_, ?_, ?_⟩
    · apply Nat.lt_succ_of_le
      rw [Nat.mul_succ 4 (k+1),he]
      exact Nat.add_le_add_left hz _
    · rw [he, Nat.mul_succ 4 (k+1), Nat.add_right_comm _ (q^(4*k)) 1]
      exact Nat.add_le_add (Nat.add_le_add_left (by decide +kernel : 1 ≤ 4) _) hh
    · rw [Nat.mul_succ 4 k, Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_add_left _ _)
        (Nat.le_trans (Nat.le_of_eq he.symm) (Nat.le_succ _)))

theorem round_size (hq : 2 ≤ q) (hc : q^(4*k) ≤ n*q^4)
    (hs : s ≤ (q-1)*(2*k+3)) :
    q^(2*s) ≤ (n*q^10)^(q-1) := by
  calc
    _ ≤ q^(2*((q-1)*(2*k+3))) :=
      Nat.pow_le_pow_right (Nat.le_trans (by decide +kernel : 1 ≤ 2) hq) (Nat.mul_le_mul_left _ hs)
    _ = (q^(4*k) * q^6)^(q-1) := by
      have he : 2*(2*k+3) = 4*k+6 := by rw [Nat.mul_add, ← Nat.mul_assoc]
      rw [← Nat.pow_add, ← Nat.pow_mul, Nat.mul_left_comm 2, Nat.mul_comm (4*k+6), he]
    _ ≤ (n*q^4 * q^6)^(q-1) := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hc) _
    _ = _ := by rw [Nat.mul_assoc n, ← Nat.pow_add]

end Hamming

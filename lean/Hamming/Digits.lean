-- SPDX-License-Identifier: Apache-2.0
import Hamming.Folds

/-! Integer estimates for a single alphabet position. -/

namespace Hamming

private theorem decay (a k : ℕ) (hk : k ≤ a) :
    (a+1)^k * (a+1-k) ≤ a^k * (a+1) := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have hka := Nat.le_trans (Nat.le_succ k) hk
    have e : (a+1)*(a+1-(k+1)) ≤ (a+1-k)*a := by
      rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub hka, Nat.succ_mul, Nat.succ_mul, Nat.mul_comm a]
      exact Nat.add_le_add_left (Nat.sub_le _ _) _
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ e) ?_
    rw [← Nat.mul_assoc, Nat.mul_assoc (a^k), Nat.mul_comm a (a+1), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right a (ih hka)

theorem digit (b q : ℕ) (hp : 1 ≤ b) (hq : b ≤ q) :
    q^(b-1) ≤ b^(q-1) := by
  induction q, hq using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ q h ih =>
    let r := q+1-(b-1)
    have hb := Nat.le_trans (Nat.sub_le b 1) h
    have hr : 1 ≤ r := Nat.sub_pos_of_lt (Nat.lt_succ_of_le hb)
    have he : q+1 ≤ b*r := by
      have h' := Nat.mul_le_mul_left (b-1) hr
      rw [Nat.mul_one] at h'
      calc
        q+1 = b-1+r := (Nat.add_sub_of_le (Nat.le_trans hb (Nat.le_succ _))).symm
        _ ≤ (b-1)*r+r := Nat.add_le_add_right h' _
        _ = b*r := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
    have step : (q+1)^(b-1) ≤ q^(b-1)*b := by
      apply Nat.le_of_mul_le_mul_right _ hr
      rw [Nat.mul_assoc]
      exact Nat.le_trans (decay q (b-1) hb) (Nat.mul_le_mul_left _ he)
    refine Nat.le_trans step ?_
    rw [Nat.succ_sub (Nat.le_trans hp h), Nat.pow_succ]
    exact Nat.mul_le_mul_right b ih

theorem slot_bound {q b t h : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (hb' : b ≤ q)
    (ht : 1 ≤ t) (ht' : t ≤ q) (hc : 2*q ≤ b+t+h) :
    q^(2*(q-1)) ≤ (b*t)^(q-1)*q^h := by
  rw [Nat.mul_pow]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (digit b q hb hb') (digit t q ht ht')))
  rw [← Nat.pow_add, ← Nat.pow_add]
  have hp := Nat.le_trans (by decide +kernel : 1 ≤ 2) hq
  apply Nat.pow_le_pow_right hp
  apply Nat.le_of_add_le_add_right (b := 2)
  have hl : 2*(q-1)+2 = 2*q := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
  have hr : (b-1)+(t-1)+h+2 = b+t+h := by
    rw [Nat.add_right_comm _ h, Nat.add_assoc (b-1), Nat.add_succ (t-1) 1,
      Nat.sub_add_cancel ht, Nat.succ_eq_add_one, ← Nat.add_assoc, Nat.add_right_comm _ t, Nat.sub_add_cancel hb]
  rw [hl,hr]
  exact hc

end Hamming

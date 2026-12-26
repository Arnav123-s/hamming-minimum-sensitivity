-- SPDX-License-Identifier: Apache-2.0
import Hamming.Local
import Hamming.Testable

/-! Small dimensions use a strict majority of zero symbols. -/

namespace Hamming
open Finset

variable {n q : ℕ} [NeZero q]

noncomputable def zerosAt (x : Word (Fin n) q) := univ.filter fun i => x i = 0

noncomputable def majority (x : Word (Fin n) q) := decide (n/2 < (zerosAt x).card)

theorem majority_essential (w : Fin q) (hw : w ≠ 0) :
    essential (majority (n := n) (q := q)) := by
  intro i
  have hs : n/2 ≤ (omitOne univ i).card := by
    rw [count_omit (mem_univ _), count_fin]
    exact Nat.le_sub_of_add_le (Nat.div_lt_self (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
      (by decide +kernel : 1 < 2))
  obtain ⟨A,ha,hc⟩ := pick_count hs
  have hi : i ∉ A := fun h => (mem_filter.1 (ha h)).2 rfl
  let x : Word (Fin n) q := fun j => if j ∈ A then 0 else w
  have hx : zerosAt x = A := by
    ext j
    by_cases h : j ∈ A <;> simp [zerosAt,x,h,hw]
  have hy : zerosAt (put x i 0) = insert i A := by
    ext j
    by_cases h : j = i
    · subst j; simp [zerosAt]
    by_cases hj : j ∈ A <;> simp [zerosAt, put_of_ne _ h, x, hj, hw, h]
  refine ⟨x,0,?_⟩
  unfold majority
  rw [hx,hy,card_insert_of_not_mem hi,hc,decide_eq_true (Nat.lt_succ_self _),
    decide_eq_false (Nat.lt_irrefl _)]
  decide +kernel

private theorem move_zeros (x : Word (Fin n) q) (i : Fin n) (a : Fin q) :
    zerosAt (put x i a) ⊆ insert i (zerosAt x) ∧
      zerosAt x ⊆ insert i (zerosAt (put x i a)) := by
  constructor <;> intro j hj <;> by_cases h : j = i
  · exact mem_insert.2 (.inl h)
  · exact mem_insert.2 (.inr (by simpa [zerosAt, put_of_ne _ h] using hj))
  · exact mem_insert.2 (.inl h)
  · exact mem_insert.2 (.inr (by simpa [zerosAt, put_of_ne _ h] using hj))

theorem majority_bound (hn : n ≤ 8) :
    sensitivity (majority (n := n) (q := q)) ≤ (q-1)*5 := by
  apply sensitivity_le
  intro x
  let Z := zerosAt x
  let B := univ.filter fun j => x j ≠ 0
  let A := if Z.card = n/2 then B else if Z.card = n/2+1 then Z else ∅
  have hh : ∀ i : Fin 9, i.val/2+1 ≤ 5 ∧ i.val ≤ i.val/2+5 := by decide +kernel
  obtain ⟨hZ,hB⟩ := hh ⟨n, Nat.lt_succ_of_le hn⟩
  change n/2+1 ≤ 5 at hZ
  change n ≤ n/2+5 at hB
  have ha : A.card ≤ 5 := by
    by_cases h : Z.card = n/2
    · have he : Z.card+B.card = n := (count_partition univ (fun i => x i = 0)).trans (count_fin n)
      rw [h] at he
      rw [show A = B from if_pos h]
      exact Nat.le_of_add_le_add_left (Nat.le_trans (Nat.le_of_eq he) hB)
    by_cases h' : Z.card = n/2+1
    · rw [show A = Z by unfold A; rw [if_neg h, if_pos h'],h']
      exact hZ
    rw [show A = ∅ by unfold A; rw [if_neg h, if_neg h']]
    exact Nat.zero_le _
  refine Nat.le_trans (by_sites x A ?_) (Nat.mul_le_mul_left _ ha)
  intro i a hd
  let W := zerosAt (put x i a)
  have H : decide (n/2 < W.card) ≠ decide (n/2 < Z.card) := hd
  have h1 : W ⊆ insert i Z := (move_zeros x i a).1
  have h2 : Z ⊆ insert i W := (move_zeros x i a).2
  by_cases h : n/2 < Z.card
  · have hw : W.card ≤ n/2 := by
      by_contra hw
      exact H (by simp [h, Nat.lt_of_not_ge hw])
    have hz := Nat.le_trans (count_mono h2) (count_insert _ _)
    have hi : i ∈ Z := by
      by_contra hi
      have h' : Z ⊆ W := by
        intro j hj
        rcases mem_insert.1 (h2 hj) with he|he
        · subst j; exact False.elim (hi hj)
        exact he
      exact Nat.not_le_of_gt h (Nat.le_trans (count_mono h') hw)
    have he : Z.card = n/2+1 := Nat.le_antisymm (Nat.le_trans hz (Nat.succ_le_succ hw)) h
    unfold A
    rw [if_neg (Nat.ne_of_gt h),if_pos he]
    exact hi
  · have hw : n/2 < W.card := by
      by_contra hw
      exact H (by simp [h,hw])
    have hz := Nat.le_trans (count_mono h1) (count_insert _ _)
    have hi : i ∉ Z := by
      intro hi
      rw [insert_eq_of_mem hi] at h1
      exact h (Nat.lt_of_lt_of_le hw (count_mono h1))
    have he : Z.card = n/2 := Nat.le_antisymm (Nat.le_of_not_gt h)
      (Nat.le_of_succ_le_succ (Nat.le_trans hw hz))
    unfold A
    rw [if_pos he]
    exact mem_filter.2 ⟨mem_univ _,fun e => hi (mem_filter.2 ⟨mem_univ _,e⟩)⟩

end Hamming

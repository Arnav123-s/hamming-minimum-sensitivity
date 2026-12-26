-- SPDX-License-Identifier: Apache-2.0
import Hamming.Folds

/-! Elementary counting and selection without an order structure on finite sets. -/

namespace Hamming
open Finset

variable {α : Type} {s t : Finset α} {a : α}

theorem tally_filter (s : Finset α) (P : α → Prop) [DecidablePred P] (f : α → ℕ) :
    tally (s.filter P) f = tally s (fun i => if P i then f i else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    have hn : a ∉ s.filter P := fun h => ha (mem_filter.1 h).1
    rw [filter_insert, tally_add ha]
    by_cases hp : P a
    · rw [if_pos hp, if_pos hp, tally_add hn, ih]
    rw [if_neg hp, if_neg hp, Nat.zero_add, ih]

theorem count_filter (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (s.filter P).card = tally s (fun i => if P i then 1 else 0) := by
  rw [← tally_filter s P (fun _ => 1), tally_const, Nat.mul_one]

theorem count_mono (h : s ⊆ t) : s.card ≤ t.card := by
  classical
  have he : (t.filter fun i => i ∈ s) = s := by
    ext i
    exact mem_filter.trans ⟨And.right, fun hi => ⟨h hi,hi⟩⟩
  calc
    _ = tally t (fun i => if i ∈ s then 1 else 0) := by rw [← count_filter,he]
    _ ≤ tally t (fun _ => 1) := by
      refine tally_le fun i _ => ?_
      split
      · exact Nat.le_refl _
      exact Nat.zero_le _
    _ = _ := by rw [tally_const,Nat.mul_one]

theorem count_pos (h : s.Nonempty) : 1 ≤ s.card := by
  obtain ⟨a,ha⟩ := h
  have hl := count_mono (singleton_subset_iff.2 ha)
  rwa [card_singleton] at hl

theorem count_insert [DecidableEq α] (a : α) (s : Finset α) :
    (insert a s).card ≤ s.card+1 := by
  by_cases h : a ∈ s
  · rw [insert_eq_of_mem h]
    exact Nat.le_succ _
  exact Nat.le_of_eq (card_insert_of_not_mem h)

theorem zero_empty (h : s.card = 0) : s = ∅ := by
  apply eq_empty_of_forall_not_mem
  intro i hi
  exact Nat.ne_of_gt (count_pos ⟨i,hi⟩) h

theorem count_point [DecidableEq α] (ha : a ∈ s) (v : ℕ) :
    tally s (fun i => if i = a then v else 0) = v := by
  have he : (s.filter fun i => i = a) = {a} := by
    ext i
    rw [mem_filter, mem_singleton]
    exact ⟨And.right, fun h => ⟨h.symm ▸ ha,h⟩⟩
  rw [← tally_filter s _ (fun _ => v),he,tally_const,card_singleton,Nat.one_mul]

theorem count_partition (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (s.filter P).card + (s.filter fun a => ¬ P a).card = s.card := by
  rw [count_filter, count_filter, ← tally_plus]
  calc
    _ = tally s (fun _ => 1) := tally_congr fun i _ => by by_cases h : P i <;> simp [h]
    _ = _ := by rw [tally_const, Nat.mul_one]

noncomputable def omitOne [DecidableEq α] (s : Finset α) (a : α) := s.filter fun b => b ≠ a

theorem count_omit [DecidableEq α] (ha : a ∈ s) : (omitOne s a).card = s.card-1 := by
  have h := count_partition s (fun i => i = a)
  rw [count_filter, count_point ha] at h
  exact (Nat.sub_eq_of_eq_add (h.symm.trans (Nat.add_comm _ _))).symm

theorem pick_count {k : ℕ} (h : k ≤ s.card) : ∃ t ⊆ s, t.card = k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    exact ⟨∅, empty_subset _, (Nat.eq_zero_of_le_zero h).symm⟩
  | @insert a s ha ih =>
    cases k with
    | zero => exact ⟨∅,empty_subset _,rfl⟩
    | succ k =>
      rw [card_insert_of_not_mem ha] at h
      obtain ⟨t,ht,he⟩ := ih (Nat.le_of_succ_le_succ h)
      refine ⟨insert a t, ?_, ?_⟩
      · intro i hi
        exact mem_insert.2 ((mem_insert.1 hi).imp id (fun h' => ht h'))
      rw [card_insert_of_not_mem (fun h' => ha (ht h')), he]

theorem pick_min (f : α → ℕ) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, f a ≤ f b := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨a,ha⟩ := hs; exact False.elim (not_mem_empty _ ha)
  | @insert a s ha ih =>
    rcases Classical.em s.Nonempty with h|h
    · obtain ⟨b,hb,hmin⟩ := ih h
      rcases Nat.le_total (f a) (f b) with h'|h'
      · refine ⟨a,mem_insert_self _ _,fun i hi => ?_⟩
        rcases mem_insert.1 hi with e|e
        · subst i; exact Nat.le_refl _
        exact Nat.le_trans h' (hmin _ e)
      refine ⟨b,mem_insert_of_mem hb,fun i hi => ?_⟩
      rcases mem_insert.1 hi with e|e
      · subst i; exact h'
      exact hmin _ e
    refine ⟨a,mem_insert_self _ _, fun i hi => ?_⟩
    rcases mem_insert.1 hi with e|e
    · subst i; exact Nat.le_refl _
    exact False.elim (h ⟨i,e⟩)

end Hamming

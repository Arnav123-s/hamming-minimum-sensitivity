-- SPDX-License-Identifier: Apache-2.0
import Hamming.Enumerate

/-! A rectangular set of words has size equal to the product of its
side lengths. Induct on the coordinates free to vary, fixing a default
word on the remaining coordinates. -/

namespace Hamming
open Finset

variable {ι β : Type} [DecidableEq ι]

private def fits (A : ι → Finset β) (d : ι → β) (s : Finset ι) (x : ι → β) :=
  (∀ j ∈ s, x j ∈ A j) ∧ (∀ j, j ∉ s → x j = d j)

private theorem extend (A : ι → Finset β) (d : ι → β) (s : Finset ι) :
    ∃ U : Finset (ι → β), (∀ x, x ∈ U ↔ fits A d s x) ∧
      U.card = times s (fun j => (A j).card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{d},fun x => ?_, rfl⟩
    rw [mem_singleton]
    exact ⟨fun h => ⟨fun i hi => False.elim (not_mem_empty _ hi), fun i _ => congrFun h i⟩,
      fun h => funext fun i => h.2 _ (not_mem_empty _)⟩
  | @insert i s hi ih =>
    obtain ⟨U,hU,hc⟩ := ih
    let G := fun a => rangeOn U fun x => Function.update x i a
    refine ⟨gather (A i) G, fun x => ?_, ?_⟩
    · rw [mem_gather]
      constructor
      · rintro ⟨a,ha,hx⟩
        obtain ⟨z,hz,rfl⟩ := mem_range.1 hx
        obtain ⟨he,hf⟩ := (hU _).1 hz
        constructor
        · intro j hj
          by_cases e : j = i
          · subst j; rwa [Function.update_self]
          rw [Function.update_of_ne e]
          exact he j ((mem_insert.1 hj).resolve_left e)
        intro j hj
        have h := not_or.mp (mt mem_insert.2 hj)
        rw [Function.update_of_ne h.1, hf _ h.2]
      · rintro ⟨he,hf⟩
        refine ⟨x i, he _ (mem_insert_self _ _), mem_range.2
          ⟨Function.update x i (d i), (hU _).2 ⟨?_,?_⟩,?_⟩⟩
        · intro j hj
          have hn : j ≠ i := fun e => hi (e ▸ hj)
          rw [Function.update_of_ne hn]
          exact he _ (mem_insert_of_mem hj)
        · intro j hj
          by_cases e : j = i
          · subst j; rw [Function.update_self]
          rw [Function.update_of_ne e, hf _ (fun h => (mem_insert.1 h).elim e hj)]
        · rw [Function.update_idem, Function.update_eq_self]
    · have hd : ∀ a ∈ A i, ∀ b ∈ A i, ∀ x ∈ G a, x ∈ G b → a = b := by
        intro a _ b _ x hx hy
        obtain ⟨z,_,hz⟩ := mem_range.1 hx
        obtain ⟨w,_,hw⟩ := mem_range.1 hy
        simpa only [Function.update_self] using congrFun (hz.trans hw.symm) i
      have hg (a : β) : (G a).card = U.card := by
        apply count_range
        intro x hx y hy h
        funext j
        by_cases e : j = i
        · subst j
          exact ((hU x).1 hx).2 i hi |>.trans (((hU y).1 hy).2 i hi).symm
        simpa only [Function.update_of_ne e] using congrFun h j
      rw [count_gather G hd,tally_congr (g := fun _ => U.card) (fun a _ => hg a),
        tally_const,hc,times_add hi]

theorem times_zero {s : Finset ι} {f : ι → ℕ} {i : ι} (hi : i ∈ s) (h : f i = 0) :
    times s f = 0 := by
  induction s using Finset.induction_on with
  | empty => exact False.elim (not_mem_empty _ hi)
  | @insert a s ha ih =>
    rw [times_add ha]
    rcases mem_insert.1 hi with e|e
    · subst i; rw [h,Nat.zero_mul]
    rw [ih e,Nat.mul_zero]

variable [Fintype ι]

theorem box_exists (A : ι → Finset β) :
    ∃ U : Finset (ι → β), (∀ x, x ∈ U ↔ ∀ j, x j ∈ A j) ∧
      U.card = times univ (fun j => (A j).card) := by
  rcases Classical.em (∀ i, (A i).Nonempty) with h|h
  · obtain ⟨U,hU,hc⟩ := extend A (fun i => (h i).choose) univ
    exact ⟨U,fun x => by rw [hU]; simp [fits],hc⟩
  obtain ⟨i,hi⟩ := Classical.not_forall.mp h
  refine ⟨∅,fun x => iff_of_false (not_mem_empty _) (fun hx => hi ⟨x i,hx i⟩),?_⟩
  have he : A i = ∅ := eq_empty_of_forall_not_mem fun b hb => hi ⟨b,hb⟩
  exact (times_zero (mem_univ i) (by change (A i).card = 0; rw [he,card_empty]) (f := fun j => (A j).card)).symm

noncomputable def box (A : ι → Finset β) := (box_exists A).choose

theorem mem_box {A : ι → Finset β} {x : ι → β} :
    x ∈ box A ↔ ∀ i, x i ∈ A i := (box_exists A).choose_spec.1 x

theorem count_box (A : ι → Finset β) :
    (box A).card = times univ (fun j => (A j).card) := (box_exists A).choose_spec.2

noncomputable def funType [Fintype β] : Fintype (ι → β) :=
  ⟨box (fun _ => univ),fun _ => mem_box.2 fun _ => mem_univ _⟩

attribute [scoped instance] funType

@[simp] theorem count_fun [Fintype β] :
    (univ : Finset (ι → β)).card = (univ : Finset β).card ^ (univ : Finset ι).card :=
  (count_box (fun _ : ι => (univ : Finset β))).trans (times_const _ _)

end Hamming

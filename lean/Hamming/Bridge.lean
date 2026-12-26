-- SPDX-License-Identifier: Apache-2.0
import Hamming.Model
import Hamming.Testable

/-! Correspondence with the graph definition. The vertices counted at a word
are exactly its differently colored neighbors, each counted once. -/

namespace Hamming
open Finset
variable {n q : ℕ} {Y : Type*} [DecidableEq Y]

def along (i : Fin n) (x z : Word (Fin n) q) : Prop :=
  z i ≠ x i ∧ ∀ j, j ≠ i → z j = x j

theorem along_put {i : Fin n} {x z : Word (Fin n) q} (h : along i x z) :
    put x i (z i) = z := by
  funext j
  by_cases e : j = i
  · subst j; rw [put_self]
  rw [put_of_ne _ e, h.2 j e]

omit [DecidableEq Y] in
theorem essential_iff (f : Word (Fin n) q → Y) :
    essential f ↔ ∀ i, ∃ x z, along i x z ∧ f z ≠ f x := by
  constructor
  · intro h i
    obtain ⟨x,a,ha⟩ := h i
    refine ⟨x,put x i a,⟨?_,fun j hj => put_of_ne _ hj _⟩,ha⟩
    rw [put_self]
    intro e
    rw [e,put_same] at ha
    exact ha rfl
  intro h i
  obtain ⟨x,z,hz,hd⟩ := h i
  refine ⟨x,z i,?_⟩
  rwa [along_put hz]

noncomputable def neighbors (f : Word (Fin n) q → Y) (x : Word (Fin n) q) :=
  univ.filter fun z : Word (Fin n) q => (∃ i, z i ≠ x i ∧ ∀ j, j ≠ i → z j = x j) ∧ f z ≠ f x

theorem neighbor_count (f : Word (Fin n) q → Y) (x : Word (Fin n) q) :
    degreeAt f x = (neighbors f x).card := by
  let target := fun p : Fin n × Fin q => put x p.1 p.2
  have hdiff (p : Fin n × Fin q) (hp : p ∈ changes f x) : p.2 ≠ x p.1 := by
    intro he
    have h := mem_changes.1 hp
    rw [he,put_same] at h
    exact h rfl
  have inject : ∀ p ∈ changes f x, ∀ r ∈ changes f x, target p = target r → p = r := by
    rintro ⟨i,a⟩ hp ⟨j,b⟩ _ he
    change put x i a = put x j b at he
    have h := congrFun he i
    by_cases e : i = j
    · subst j
      rw [put_self,put_self] at h
      exact Prod.ext rfl h
    rw [put_self,put_of_ne _ e] at h
    exact False.elim (hdiff _ hp h)
  have hs : rangeOn (changes f x) target = neighbors f x := by
    ext z
    rw [mem_range,neighbors,mem_filter]
    constructor
    · rintro ⟨p,hp,rfl⟩
      refine ⟨mem_univ _,⟨p.1,?_,fun _ hj => put_of_ne _ hj _⟩,mem_changes.1 hp⟩
      simpa only [target,put_self] using hdiff p hp
    rintro ⟨_,⟨i,hz⟩,hd⟩
    refine ⟨(i,z i),mem_changes.2 ?_,along_put (i := i) hz⟩
    change f (put x i (z i)) ≠ f x
    rwa [along_put (i := i) hz]
  exact (count_range inject).symm.trans (congrArg Finset.card hs)

theorem sensitivity_max (hq : 2 ≤ q) (f : Word (Fin n) q → Y) :
    ∃ x, sensitivity f = (neighbors f x).card ∧
      ∀ z, (neighbors f z).card ≤ (neighbors f x).card := by
  have hp : 0 < q := Nat.le_trans (by decide +kernel : 1 ≤ 2) hq
  have ha (s : Finset (Word (Fin n) q)) (hs : s.Nonempty) :
      ∃ x ∈ s, peak s (degreeAt f) = degreeAt f x := by
    induction s using Finset.induction_on with
    | empty => obtain ⟨x,h⟩ := hs; exact False.elim (not_mem_empty _ h)
    | @insert x s hx ih =>
      rw [peak_add hx]
      rcases Classical.em s.Nonempty with h|h
      · obtain ⟨y,hy,he⟩ := ih h
        rw [he]
        rcases Nat.le_total (degreeAt f x) (degreeAt f y) with h'|h'
        · exact ⟨y,mem_insert_of_mem hy,Nat.max_eq_right h'⟩
        exact ⟨x,mem_insert_self _ _,Nat.max_eq_left h'⟩
      have he := eq_empty_of_forall_not_mem (s := s) (fun i hi => h ⟨i,hi⟩)
      rw [he,peak_nil]
      exact ⟨x,mem_insert_self _ _,Nat.max_eq_left (Nat.zero_le _)⟩
  obtain ⟨x,_,he⟩ := ha univ ⟨fun _ => ⟨0,hp⟩,mem_univ _⟩
  have hh : sensitivity f = (neighbors f x).card := he.trans (neighbor_count _ _)
  exact ⟨x,hh,fun z => by rw [← hh,← neighbor_count]; exact le_sensitivity f z⟩

end Hamming

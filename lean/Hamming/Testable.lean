-- SPDX-License-Identifier: Apache-2.0
import Hamming.Enumerate

/-! Decide finite predicates by counting exceptions. These instances
are used for the small kernel-evaluated tables. -/

namespace Hamming
open Finset

noncomputable def allDec {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    Decidable (∀ i, P i) :=
  decidable_of_iff ((univ.filter fun i => ¬P i).card = 0) (by
    constructor
    · intro h i
      by_contra hi
      have hm : i ∈ univ.filter (fun j => ¬P j) := mem_filter.2 ⟨mem_univ _,hi⟩
      rw [zero_empty h] at hm
      exact not_mem_empty _ hm
    · intro h
      have he : univ.filter (fun i => ¬P i) = ∅ :=
        eq_empty_of_forall_not_mem fun i hi => (mem_filter.1 hi).2 (h i)
      rw [he,card_empty])

noncomputable def someDec {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    Decidable (∃ i, P i) :=
  decidable_of_iff ((univ.filter P).card ≠ 0) (by
    constructor
    · intro h
      by_contra he
      have hh : univ.filter P = ∅ :=
        eq_empty_of_forall_not_mem fun i hi => he ⟨i,(mem_filter.1 hi).2⟩
      exact h (by rw [hh,card_empty])
    · rintro ⟨i,hi⟩
      exact Nat.ne_of_gt (count_pos ⟨i,mem_filter.2 ⟨mem_univ _,hi⟩⟩))

noncomputable def sameFn {ι β : Type} [Fintype ι] [DecidableEq β] :
    DecidableEq (ι → β) := fun x y =>
  letI : Decidable (∀ i, x i = y i) := allDec _
  decidable_of_iff (∀ i, x i = y i) ⟨funext,congrFun⟩

attribute [scoped instance 2000] allDec someDec sameFn

end Hamming

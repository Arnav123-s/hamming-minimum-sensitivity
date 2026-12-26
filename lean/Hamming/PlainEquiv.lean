-- SPDX-License-Identifier: Apache-2.0
import Hamming.Enumerate

/-! Enumerate a finite set injectively, then number a finite type. -/

namespace Hamming
open Finset

variable {α β : Type}

private theorem index_set (s : Finset α) :
    ∀ k : ℕ, s.card = k → ∃ e : Fin k → α, Function.Injective e ∧
      (∀ i, e i ∈ s) ∧ (∀ a ∈ s, ∃ i, e i = a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k hk
    subst k
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    exact fun _ h => False.elim (not_mem_empty _ h)
  | @insert a s ha ih =>
    intro k hk
    rw [card_insert_of_not_mem ha] at hk
    subst k
    obtain ⟨g,hg,hg',hg''⟩ := ih s.card rfl
    let e : Fin (s.card + 1) → α := Fin.cases a g
    have hz : e 0 = a := rfl
    have hs (i : Fin s.card) : e i.succ = g i := by simp [e]
    refine ⟨e,?_,?_,?_⟩
    · intro i j
      induction i using Fin.cases <;> induction j using Fin.cases
      · exact fun _ => rfl
      · intro h
        rw [hz, hs] at h
        exact False.elim (ha (h.symm ▸ hg' _))
      · intro h
        rw [hs, hz] at h
        exact False.elim (ha (h ▸ hg' _))
      · intro h
        rw [hs,hs] at h
        exact congrArg Fin.succ (hg h)
    · intro i
      induction i using Fin.cases
      · rw [hz]; exact mem_insert_self _ _
      · rw [hs]; exact mem_insert_of_mem (hg' _)
    · intro b hb
      rcases mem_insert.1 hb with h|h
      · exact ⟨0,hz.trans h.symm⟩
      obtain ⟨i,hi⟩ := hg'' b h
      exact ⟨i.succ,(hs _).trans hi⟩

noncomputable def numbering [Fintype α] [Fintype β] (h : (univ : Finset α).card = (univ : Finset β).card)
    : α ≃ β := by
  let k := (univ : Finset β).card
  have hh (γ : Type) [Fintype γ] (e : (univ : Finset γ).card = k) : Nonempty (Fin k ≃ γ) := by
    obtain ⟨g,hg,_,ho⟩ := index_set univ k e
    exact ⟨Equiv.ofBijective g ⟨hg,fun y => ho _ (mem_univ y)⟩⟩
  exact (Classical.choice (hh α h)).symm.trans (Classical.choice (hh β rfl))

end Hamming

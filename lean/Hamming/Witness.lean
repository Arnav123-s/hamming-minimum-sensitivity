-- SPDX-License-Identifier: Apache-2.0
import Hamming.Local
import Hamming.Testable

/-! Nonempty examples and negative controls for the exact model. -/

namespace Hamming.Checks
open Finset

noncomputable def pulse (x : Word (Fin 1) 3) : Bool := decide (x 0 = 0)
noncomputable def diagonal (x : Word (Fin 2) 3) : Bool := decide (x 0 = x 1)
noncomputable def constant (_ : Word (Fin 2) 2) : Bool := false

set_option maxHeartbeats 5000000

private theorem full {n q : ℕ} (f : Word (Fin n) q → Bool) :
    sensitivity f ≤ (q-1)*n := by
  apply sensitivity_le
  intro x
  have h := by_sites (f := f) x univ (fun _ _ _ => mem_univ _)
  rwa [count_fin] at h

theorem two_neighbors :
    degreeAt pulse (fun _ => 0) = 2 ∧ degreeAt pulse (fun _ => 1) = 1 ∧
    sensitivity pulse = 2 := by
  have h : degreeAt pulse (fun _ => 0) = 2 := by decide +kernel
  refine ⟨h, by decide +kernel, Nat.le_antisymm (full pulse) ?_⟩
  exact Nat.le_trans (Nat.le_of_eq h.symm) (le_sensitivity _ _)

theorem two_directions :
    degreeAt diagonal (fun _ => 0) = 4 ∧
    degreeAt diagonal (fun i => if i = 0 then 0 else 1) = 2 ∧
    sensitivity diagonal = 4 := by
  have h : degreeAt diagonal (fun _ => 0) = 4 := by decide +kernel
  refine ⟨h, by decide +kernel, Nat.le_antisymm (full diagonal) ?_⟩
  exact Nat.le_trans (Nat.le_of_eq h.symm) (le_sensitivity _ _)

theorem diagonal_essential : essential diagonal := by
  intro i
  refine ⟨fun _ => 0, 1, ?_⟩
  revert i
  decide +kernel

theorem diagonal_onto : Function.Surjective diagonal := by
  intro b
  cases b
  · exact ⟨fun i => if i = 0 then 0 else 1, rfl⟩
  · exact ⟨fun _ => 0, rfl⟩

theorem need_essential :
    ¬ essential constant ∧ ¬ (2 : ℕ) ^ (2 - 1) ≤ 2 ^ (2 * sensitivity constant + (2 - 2)) := by
  constructor
  · intro he
    obtain ⟨x,a,h⟩ := he 0
    exact h rfl
  · have he : sensitivity constant = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply sensitivity_le
      intro x
      have hh : changes constant x = ∅ :=
        eq_empty_of_forall_not_mem fun _ h => (mem_changes.1 h) rfl
      exact Nat.le_of_eq (by rw [degreeAt,hh,card_empty])
    rw [he]
    decide +kernel

theorem need_alphabet (f : Word (Fin 1) 1 → Bool) : ¬ essential f := by
  intro he
  obtain ⟨x,a,h⟩ := he 0
  exact h (congrArg f (Subsingleton.elim _ _))

theorem need_dimension (f : Word (Fin 0) 2 → Bool) :
    ¬ (2 : ℕ) ^ (2 * sensitivity f) ≤ (0 * 2 ^ 10) ^ (2 - 1 : ℕ) := by
  exact Nat.not_le_of_gt (Nat.pow_pos (by decide +kernel : 0 < 2))

end Hamming.Checks

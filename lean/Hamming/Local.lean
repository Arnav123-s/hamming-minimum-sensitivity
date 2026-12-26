-- SPDX-License-Identifier: Apache-2.0
import Hamming.Model

/-! A local bound from the set of potentially changing positions, and
transport to the standard numbering of the coordinates. -/

namespace Hamming
open Finset

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
variable {q : ℕ} {f : Word ι q → Bool}

noncomputable def moving {Y : Type*} [DecidableEq Y] (f : Word ι q → Y)
    (x : Word ι q) (i : ι) := univ.filter fun a => f (put x i a) ≠ f x

theorem degree_sum [Fintype ι] {Y : Type*} [DecidableEq Y] (f : Word ι q → Y)
    (x : Word ι q) : tally univ (fun i => (moving f x i).card) = degreeAt f x := by
  unfold degreeAt changes
  rw [count_filter,tally_pairs]
  exact tally_congr fun _ _ => count_filter _ _

theorem by_sites [Fintype ι] (x : Word ι q) (A : Finset ι)
    (ha : ∀ i a, f (put x i a) ≠ f x → i ∈ A) :
    degreeAt f x ≤ (q-1)*A.card := by
  rw [← degree_sum]
  calc
    _ ≤ tally univ (fun i => if i ∈ A then q-1 else 0) := by
      apply tally_le
      intro i _
      by_cases hi : i ∈ A
      · have hs : moving f x i ⊆ omitOne univ (x i) := by
          intro a h
          refine mem_filter.2 ⟨mem_univ _,?_⟩
          intro e
          have hc := (mem_filter.1 h).2
          rw [e, put_same] at hc
          exact hc rfl
        rw [if_pos hi]
        have h := count_mono hs
        rwa [count_omit (mem_univ _), count_fin] at h
      have he : moving f x i = ∅ :=
        eq_empty_of_forall_not_mem fun a h => hi (ha _ a (mem_filter.1 h).2)
      exact Nat.le_of_eq (by rw [if_neg hi, he,card_empty])
    _ = _ := by
      have he : (univ.filter fun i => i ∈ A) = A := by ext; simp
      rw [← tally_filter univ (fun i => i ∈ A) (fun _ => q-1), he, tally_const, Nat.mul_comm]

theorem both_values (i : ι) (hf : essential f) : Function.Surjective f := by
  obtain ⟨x,a,ha⟩ := hf i
  intro b
  by_cases h : f x = b
  · exact ⟨x,h⟩
  refine ⟨put x i a, ?_⟩
  cases he : f x <;> cases he' : f (put x i a) <;> cases b <;> simp_all

noncomputable def renumber (e : ι ≃ κ) (f : Word ι q → Bool) : Word κ q → Bool := fun x => f (x ∘ e)

theorem renumber_move (e : ι ≃ κ) (x : Word κ q) (i : κ) (a : Fin q) :
    (put x i a) ∘ e = put (x ∘ e) (e.symm i) a := by
  funext j
  by_cases h : j = e.symm i
  · subst j; simp
  have h' : e j ≠ i := fun hh => h ((e.apply_eq_iff_eq_symm_apply).1 hh)
  rw [Function.comp_apply, put_of_ne _ h', put_of_ne _ h]
  rfl

theorem renumber_essential (e : ι ≃ κ) (hf : essential f) : essential (renumber e f) := by
  intro i
  obtain ⟨x,a,ha⟩ := hf (e.symm i)
  refine ⟨x ∘ e.symm,a,?_⟩
  have hh : (x ∘ e.symm) ∘ e = x := by funext j; simp
  unfold renumber
  rw [renumber_move, hh]
  exact ha

theorem renumber_bound [Fintype ι] [Fintype κ] (e : ι ≃ κ) (f : Word ι q → Bool) :
    sensitivity (renumber e f) ≤ sensitivity f := by
  apply sensitivity_le
  intro x
  refine Nat.le_trans ?_ (le_sensitivity f (x ∘ e))
  apply count_inject (fun p => (e.symm p.1, p.2))
  · intro p hp
    rw [mem_changes] at hp ⊢
    unfold renumber at hp
    rwa [renumber_move] at hp
  · intro p _ r _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (e.symm.injective h1) h2

end Hamming

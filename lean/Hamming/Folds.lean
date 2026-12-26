-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Defs

/-! Natural-valued finite sums, products and maxima. We use the elementary
fold on finite sets, so no ordered-algebra hierarchy is required. -/

namespace Hamming
open Finset

variable {α β : Type}

local instance : Std.Commutative Nat.add := ⟨Nat.add_comm⟩
local instance : Std.Associative Nat.add := ⟨Nat.add_assoc⟩
local instance : Std.Commutative Nat.mul := ⟨Nat.mul_comm⟩
local instance : Std.Associative Nat.mul := ⟨Nat.mul_assoc⟩

noncomputable def tally (s : Finset α) (f : α → ℕ) := s.fold Nat.add 0 f
noncomputable def times (s : Finset α) (f : α → ℕ) := s.fold Nat.mul 1 f
noncomputable def peak (s : Finset α) (f : α → ℕ) := s.fold Nat.max 0 f

variable {s t : Finset α} {a : α} {f g : α → ℕ}

@[simp] theorem tally_nil (f : α → ℕ) : tally ∅ f = 0 := rfl
@[simp] theorem times_nil (f : α → ℕ) : times ∅ f = 1 := rfl
@[simp] theorem peak_nil (f : α → ℕ) : peak ∅ f = 0 := rfl

theorem tally_add [DecidableEq α] (ha : a ∉ s) (f : α → ℕ) :
    tally (insert a s) f = f a + tally s f := fold_insert (op := Nat.add) ha

theorem times_add [DecidableEq α] (ha : a ∉ s) (f : α → ℕ) :
    times (insert a s) f = f a * times s f := fold_insert (op := Nat.mul) ha

theorem peak_add [DecidableEq α] (ha : a ∉ s) (f : α → ℕ) :
    peak (insert a s) f = Nat.max (f a) (peak s f) := fold_insert ha

theorem tally_congr (h : ∀ i ∈ s, f i = g i) : tally s f = tally s g := fold_congr (op := Nat.add) h

theorem times_congr (h : ∀ i ∈ s, f i = g i) : times s f = times s g := fold_congr (op := Nat.mul) h

theorem tally_le (h : ∀ i ∈ s, f i ≤ g i) : tally s f ≤ tally s g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Nat.le_refl _
  | @insert a s ha ih =>
    rw [tally_add ha, tally_add ha]
    exact Nat.add_le_add (h a (mem_insert_self _ _)) (ih fun i hi => h _ (mem_insert_of_mem hi))

theorem times_le (h : ∀ i ∈ s, f i ≤ g i) : times s f ≤ times s g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Nat.le_refl _
  | @insert a s ha ih =>
    rw [times_add ha, times_add ha]
    exact Nat.mul_le_mul (h a (mem_insert_self _ _)) (ih fun i hi => h _ (mem_insert_of_mem hi))

theorem single_tally (f : α → ℕ) (ha : a ∈ s) : f a ≤ tally s f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (not_mem_empty _ ha)
  | @insert b s hb ih =>
    rw [tally_add hb]
    rcases mem_insert.1 ha with e|e
    · subst a; exact Nat.le_add_right _ _
    exact Nat.le_trans (ih e) (Nat.le_add_left _ _)

theorem le_peak (f : α → ℕ) (ha : a ∈ s) : f a ≤ peak s f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (not_mem_empty _ ha)
  | @insert b s hb ih =>
    rw [peak_add hb]
    rcases mem_insert.1 ha with e|e
    · subst a; exact Nat.le_max_left _ _
    exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

theorem peak_le {b : ℕ} (h : ∀ i ∈ s, f i ≤ b) : peak s f ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Nat.zero_le _
  | @insert a s ha ih =>
    rw [peak_add ha]
    exact Nat.max_le.mpr ⟨h _ (mem_insert_self _ _), ih fun i hi => h _ (mem_insert_of_mem hi)⟩

theorem tally_const (s : Finset α) (v : ℕ) : tally s (fun _ => v) = s.card * v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Nat.zero_mul _).symm
  | @insert a s ha ih =>
    rw [tally_add ha, card_insert_of_not_mem ha, ih, Nat.succ_mul, Nat.add_comm]

theorem times_const (s : Finset α) (v : ℕ) : times s (fun _ => v) = v ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [times_add ha, card_insert_of_not_mem ha, ih, Nat.pow_succ, Nat.mul_comm]

theorem tally_plus (s : Finset α) (f g : α → ℕ) :
    tally s (fun i => f i + g i) = tally s f + tally s g := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [tally_add ha, tally_add ha, tally_add ha, ih]
    rw [Nat.add_assoc, Nat.add_left_comm (g a), ← Nat.add_assoc]

theorem times_mul (s : Finset α) (f g : α → ℕ) :
    times s (fun i => f i * g i) = times s f * times s g := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [times_add ha, times_add ha, times_add ha, ih]
    rw [Nat.mul_assoc, Nat.mul_left_comm (g a), ← Nat.mul_assoc]

theorem times_pow (s : Finset α) (f : α → ℕ) (d : ℕ) :
    times s (fun i => f i ^ d) = times s f ^ d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Nat.one_pow d).symm
  | @insert a s ha ih =>
    rw [times_add ha, times_add ha, ih, Nat.mul_pow]

theorem times_exp (s : Finset α) (f : α → ℕ) (q : ℕ) :
    times s (fun i => q ^ f i) = q ^ tally s f := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [times_add ha, tally_add ha, ih, Nat.pow_add]

theorem tally_swap (s : Finset α) (t : Finset β) (f : α → β → ℕ) :
    tally s (fun i => tally t (f i)) = tally t (fun j => tally s (fun i => f i j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [tally_nil, tally_const, Nat.mul_zero]
  | @insert a s ha ih =>
    simp only [tally_add ha, ih, tally_plus]

end Hamming

-- SPDX-License-Identifier: Apache-2.0
import Hamming.Box

/-! Color changes on a Hamming graph. Each target symbol is counted separately. -/

namespace Hamming
open Finset

abbrev Word (ι : Type) (q : ℕ) := ι → Fin q

variable {ι : Type} {q : ℕ} {Y : Type*} [DecidableEq ι]

noncomputable def put (x : Word ι q) (i : ι) (a : Fin q) : Word ι q := Function.update x i a

@[simp] theorem put_self (x : Word ι q) (i : ι) (a : Fin q) : put x i a i = a :=
  Function.update_self _ _ _

theorem put_of_ne (x : Word ι q) {i j : ι} (h : j ≠ i) (a : Fin q) :
    put x i a j = x j := Function.update_of_ne h _ _

@[simp] theorem put_same (x : Word ι q) (i : ι) : put x i (x i) = x :=
  Function.update_eq_self _ _

@[simp] theorem put_twice (x : Word ι q) (i : ι) (a b : Fin q) :
    put (put x i a) i b = put x i b := by simp [put]

theorem swap (x : Word ι q) {i j : ι} (h : i ≠ j) (a b : Fin q) :
    put (put x i a) j b = put (put x j b) i a := by
  funext k
  by_cases hk : k = j
  · subst k
    rw [put_self, put_of_ne _ h.symm, put_self]
  by_cases hi : k = i
  · subst k
    rw [put_of_ne _ hk, put_self, put_self]
  rw [put_of_ne _ hk, put_of_ne _ hi, put_of_ne _ hi, put_of_ne _ hk]

noncomputable def essential (f : Word ι q → Y) : Prop :=
  ∀ i : ι, ∃ (x : Word ι q) (a : Fin q), f (put x i a) ≠ f x

variable [Fintype ι] [DecidableEq Y]

noncomputable def changes (f : Word ι q → Y) (x : Word ι q) : Finset (ι × Fin q) :=
  univ.filter fun v => f (put x v.1 v.2) ≠ f x

noncomputable def degreeAt (f : Word ι q → Y) (x : Word ι q) : ℕ := (changes f x).card

noncomputable def sensitivity (f : Word ι q → Y) : ℕ := peak univ (degreeAt f)

@[simp] theorem mem_changes {f : Word ι q → Y} {x : Word ι q} {v : ι × Fin q} :
    v ∈ changes f x ↔ f (put x v.1 v.2) ≠ f x := by simp [changes]

theorem le_sensitivity (f : Word ι q → Y) (x : Word ι q) :
    degreeAt f x ≤ sensitivity f := le_peak _ (mem_univ x)

theorem sensitivity_le {f : Word ι q → Y} {b : ℕ} (h : ∀ x, degreeAt f x ≤ b) :
    sensitivity f ≤ b := peak_le fun x _ => h x

end Hamming

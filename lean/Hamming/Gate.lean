-- SPDX-License-Identifier: Apache-2.0
import Hamming.Model
import Hamming.Testable

/-! A table with one data entry. Pattern 0 is the only data-dependent row.
Bit zero is the low bit. The other fifteen outputs spell 14760, low bit first. -/

namespace Hamming
open Finset

abbrev Pattern := Fin 4 → Bool

noncomputable def gate (p : Pattern) (v : Bool) : Bool :=
  if p 3 then
    if p 2 then !(p 1 && p 0) else !(p 1)
  else if p 2 then !(p 0)
  else if p 1 || p 0 then false else v

noncomputable def risky (p : Pattern) (v : Bool) : Finset (Fin 4) :=
  univ.filter fun j => ∃ b w : Bool, gate (Function.update p j b) w ≠ gate p v ∧ b ≠ p j

noncomputable def blank : Pattern := fun _ => false

set_option maxHeartbeats 3000000

theorem gate_data (v : Bool) : gate blank v = v := rfl

private noncomputable def row (a b c d : Bool) : Pattern :=
  fun j => if j = 0 then a else if j = 1 then b else if j = 2 then c else d

private theorem row_eq (p : Pattern) : row (p 0) (p 1) (p 2) (p 3) = p := by
  funext j
  have h : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel
  rcases h j with e|e|e|e <;> subst j <;> rfl

theorem gate_fixed : ∀ (p : Pattern) (v w : Bool), p ≠ blank → gate p v = gate p w := by
  have h : ∀ a b c d v w : Bool, row a b c d ≠ blank →
      gate (row a b c d) v = gate (row a b c d) w := by decide +kernel
  intro p
  simpa only [row_eq] using h (p 0) (p 1) (p 2) (p 3)

theorem gate_limit : ∀ (p : Pattern) (v : Bool), (risky p v).card ≤ 2 := by
  have h : ∀ a b c d v : Bool, (risky (row a b c d) v).card ≤ 2 := by decide +kernel
  intro p
  simpa only [row_eq] using h (p 0) (p 1) (p 2) (p 3)

theorem gate_tight : ∀ v : Bool, (risky blank v).card = 2 := by decide +kernel

theorem blank_move : ∀ j : Fin 4, Function.update blank j true ≠ blank := by
  decide +kernel

end Hamming

namespace Hamming.Checks

noncomputable def tri (x : Word (Fin 3) 3) : Fin 3 := if x 0 = 0 then x 1 else 1 - x 2

noncomputable def pair (a b : Fin 3) : Fin 3 × Fin 3 :=
  let x : Word (Fin 3) 3 := fun j => if j = 0 then 0 else if j = 1 then a else b
  (tri x, tri (put x 0 1))

theorem ternary_turn :
    pair 0 0 = (0,1) ∧ pair 1 0 = (1,1) ∧ pair 0 1 = (0,0) ∧
    pair 1 1 = (1,0) ∧ pair 2 0 = (2,1) := by decide +kernel

end Hamming.Checks

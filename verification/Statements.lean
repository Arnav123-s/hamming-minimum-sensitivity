-- SPDX-License-Identifier: Apache-2.0
import Hamming

open Hamming

/-! Closed type assignments independent of theorem inference. -/

universe u

#check @Hamming.universal
#check @Hamming.lift
#check @Hamming.attainable

example : ∀ {n q : ℕ} {Y : Type u} [DecidableEq Y], 2 ≤ q →
    ∀ f : (Fin n → Fin q) → Y, essential f →
      n^(q-1) ≤ q^(2*sensitivity f+(q-2)) :=
  @Hamming.universal

example : ∀ {k m q : ℕ}, 2 ≤ q → 1 ≤ m → m ≤ q^(4*k) →
    ∃ f : (Fin (4*(k+1)+m) → Fin q) → Bool, Function.Surjective f ∧ essential f ∧
      sensitivity f ≤ (q-1)*(2*k+3) :=
  @Hamming.lift

example : ∀ {n q : ℕ}, 2 ≤ q → 1 ≤ n →
    ∃ f : (Fin n → Fin q) → Bool, Function.Surjective f ∧ essential f ∧
      q^(2*sensitivity f) ≤ (n*q^10)^(q-1) :=
  @Hamming.attainable

-- SPDX-License-Identifier: Apache-2.0
import Hamming.Switch
import Hamming.PlainEquiv

/-! Surplus address strings may all read slot zero. The four extra
coordinates make every address attainable with all four sums zero. -/

namespace Hamming
open Switch Finset

variable {k m q : ℕ}

theorem decoder (hm : 1 ≤ m) (hc : m ≤ q^(4*k)) :
    ∃ d : Address k q → Fin m, Function.Surjective d := by
  have h : (univ : Finset (Address k q)).card = (univ : Finset (Fin (q^(4*k)))).card := by
    simp only [Address, Word, count_fun, count_prod, count_fin]
  let e := numbering h
  let d := fun A => if h' : (e A).val < m then (⟨(e A).val,h'⟩ : Fin m) else ⟨0,hm⟩
  refine ⟨d, fun i => ?_⟩
  let t : Fin (q^(4*k)) := ⟨i.val,Nat.lt_of_lt_of_le i.isLt hc⟩
  refine ⟨e.symm t,?_⟩
  simp [d, t]

theorem lift (hq : 2 ≤ q) (hm : 1 ≤ m) (hc : m ≤ q^(4*k)) :
    ∃ f : Word (Fin (4*(k+1)+m)) q → Bool, Function.Surjective f ∧ essential f ∧
      sensitivity f ≤ (q-1)*(2*k+3) := by
  letI : NeZero q := ⟨Nat.ne_of_gt (Nat.le_trans (by decide +kernel : 1 ≤ 2) hq)⟩
  obtain ⟨d, hd⟩ := decoder hm hc
  let w : Fin q := ⟨1,hq⟩
  have hw : w ≠ 0 := by intro e; have := congrArg Fin.val e; simp [w] at this
  have he := paint_essential d hd w hw
  let e : Slot k m ≃ Fin (4*(k+1)+m) := numbering (by
    simp only [Slot, Control,count_sum,count_prod,count_opt,count_fin])
  have h := renumber_essential e he
  exact ⟨renumber e (paint d), both_values ⟨0,Nat.le_trans hm (Nat.le_add_left _ _)⟩ h, h,
    Nat.le_trans (renumber_bound e _) (paint_bound d)⟩

end Hamming

-- SPDX-License-Identifier: Apache-2.0
import Hamming.Checksum
import Hamming.Local

/-! Every control coordinate can be pivotal. At a single word, at most
two whole control blocks and one data coordinate can be pivotal. -/

namespace Hamming.Switch
open Finset

variable {k m q : ℕ} [NeZero q]
variable (d : Address k q → Fin m)

private theorem not_same_flag (x : Word (Slot k m) q)
    (j : Fin 4) (r : Option (Fin k)) (v : Fin q)
    (hc : paint d (put x (Sum.inl (j,r)) v) ≠ paint d x) :
    j ∈ risky (flags x) (datum d x) := by
  let y := put x (Sum.inl (j,r)) v
  have hne : v ≠ x (Sum.inl (j,r)) := by
    intro e
    rw [e, put_same] at hc
    exact hc rfl
  have he : flags y = Function.update (flags x) j (flags y j) := control_flags _ _ _ _
  refine mem_filter.2 ⟨mem_univ _, flags y j, datum d y, ?_, ?_⟩
  · rw [← he]
    exact hc
  intro h
  rw [h, Function.update_eq_self] at he
  by_cases hz : flags x = blank
  · have ht := leaves_blank x j r v hne hz
    exact blank_move j (ht.symm.trans (he.trans hz))
  apply hc
  change gate (flags y) (datum d y) = gate (flags x) (datum d x)
  rw [he]
  exact gate_fixed _ _ _ hz

private theorem read_site (x : Word (Slot k m) q) (i : Fin m) (v : Fin q)
    (hc : paint d (put x (Sum.inr i) v) ≠ paint d x) : i = d (address x) := by
  by_contra hi
  apply hc
  simp only [paint, data_flags, datum, data_address]
  rw [put_of_ne _ (show Sum.inr (d (address x)) ≠ (Sum.inr i : Slot k m) by
    simp [Ne.symm hi])]

theorem paint_bound : sensitivity (paint d) ≤ (q-1)*(2*k+3) := by
  apply sensitivity_le
  intro x
  let P := risky (flags x) (datum d x)
  let A := rectangle P (univ : Finset (Option (Fin k)))
  let S : Finset (Slot k m) := insert (Sum.inr (d (address x))) (rangeOn A Sum.inl)
  have hS : S.card ≤ 2*k+3 := by
    have hc : A.card ≤ 2*(k+1) := by
      unfold A
      rw [count_rectangle,count_opt,count_fin]
      exact Nat.mul_le_mul_right _ (gate_limit _ _)
    have hi : (rangeOn A (Sum.inl : Control k → Slot k m)).card = A.card :=
      count_range fun _ _ _ _ h => Sum.inl.inj h
    have h' : S.card ≤ (rangeOn A (Sum.inl : Control k → Slot k m)).card + 1 :=
      count_insert _ _
    rw [hi] at h'
    rw [Nat.mul_succ] at hc
    exact Nat.le_trans h' (Nat.succ_le_succ hc)
  refine Nat.le_trans (by_sites x S ?_) (Nat.mul_le_mul_left _ hS)
  intro i a h
  rcases i with ⟨j,r⟩ | i
  · exact mem_insert_of_mem (in_range _ (mem_rectangle.2
      ⟨not_same_flag d x j r a h,mem_univ _⟩))
  · exact mem_insert.2 (Or.inl (congrArg Sum.inr (read_site d x i a h)))

theorem paint_essential (hd : Function.Surjective d) (w : Fin q) (hw : w ≠ 0) :
    essential (paint d) := by
  intro i
  rcases i with ⟨j,r⟩ | i
  · let A : Address k q := fun _ => 0
    let p := Function.update blank j true
    let v : Fin q := if gate p false then w else 0
    let x : Word (Slot k m) q := base A v
    have hx : x (Sum.inl (j,r)) = 0 := by
      cases r with
      | none =>
        change balance (residue (univ : Finset (Fin k)) (fun _ => (0 : Fin q))) = 0
        rw [all_equal_zero]
        exact (plus_zero _).symm.trans (plus_balance 0)
      | some t => rfl
    have hy : flags (put x (Sum.inl (j,r)) w) = p :=
      leaves_blank x j r w (by rwa [hx]) (flags_base _ _)
    refine ⟨x,w,?_⟩
    have ht : paint d (put x (Sum.inl (j,r)) w) = gate p false := by
      unfold paint
      rw [hy]
      exact gate_fixed _ _ _ (blank_move j)
    rw [ht, paint_base]
    cases he : gate p false <;> simp [v,he,hw]
  · obtain ⟨A, ha⟩ := hd i
    refine ⟨base A 0,w,?_⟩
    rw [paint_base]
    simp [paint, data_flags, flags_base, gate_data, datum, data_address, address_base, ha, hw]

end Hamming.Switch

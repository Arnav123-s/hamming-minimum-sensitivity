-- SPDX-License-Identifier: Apache-2.0
import Hamming.Prefix
import Hamming.Digits
import Hamming.Local

/-! For each label fix one pair of distinct symbols. The root is the left
endpoint. A mask is another word, active at positions where it equals L. -/

namespace Hamming
open Finset

variable {n q : ℕ} {Y : Type*} [DecidableEq Y]
variable (f : Word (Fin n) q → Y) (L R : Word (Fin n) q)

noncomputable def roots (i : Fin n) :=
  univ.filter fun x : Word (Fin n) q => x i = L i ∧ f (put x i (R i)) ≠ f x

noncomputable def hazard (i : Fin n) (x : Word (Fin n) q) (j : Fin n) :=
  moving f x j ∪ moving f (put x i (R i)) j

noncomputable def choices (i : Fin n) (x : Word (Fin n) q) (j : Fin n) : Finset (Fin q) :=
  if j = i then {L j}
  else if (branches (roots f L R i) x j ∩ hazard f R i x j).card = 0 then univ
  else omitOne univ (L j)

noncomputable def tickets (i : Fin n) (x : Word (Fin n) q) :=
  box (choices f L R i x)

noncomputable def charge (i : Fin n) (x : Word (Fin n) q) (j : Fin n) :=
  (moving f x j).card + (moving f (put x i (R i)) j).card + if j = i then q-2 else 0

variable {f L R} {i j : Fin n} {x T : Word (Fin n) q} {a : Fin q}

@[simp] theorem mem_roots : x ∈ roots f L R i ↔ x i = L i ∧ f (put x i (R i)) ≠ f x := by
  simp [roots]

@[simp] theorem mem_moving : a ∈ moving f x j ↔ f (put x j a) ≠ f x := by simp [moving]

theorem ticket_active (ht : T ∈ tickets f L R i x) : T i = L i := by
  simpa [choices] using (mem_box.1 ht i)

theorem ticket_avoid (ht : T ∈ tickets f L R i x) (hne : j ≠ i) (ha : T j = L j)
    (hb : a ∈ branches (roots f L R i) x j) : a ∉ hazard f R i x j := by
  intro hh
  have hpos : 1 ≤ (branches (roots f L R i) x j ∩ hazard f R i x j).card :=
    count_pos ⟨a,mem_inter.2 ⟨hb,hh⟩⟩
  have hd := Nat.ne_of_gt hpos
  have h := mem_box.1 ht j
  simp [choices, hne, hd, ha, omitOne] at h

private theorem cover_main (hx : x ∈ roots f L R i) : (hazard f R i x i) = univ := by
  have h := (mem_roots.1 hx).2
  ext a
  simp only [hazard, mem_union, mem_moving, put_twice, mem_univ, iff_true]
  exact or_iff_not_imp_left.2 fun e => fun e' => h (e'.symm.trans (not_not.mp e))

private theorem cover_aux (hx : x ∈ roots f L R i) (hne : j ≠ i) :
    branches (roots f L R i) x j ∪ hazard f R i x j = univ := by
  ext a
  simp only [mem_union, mem_univ, iff_true]
  apply or_iff_not_imp_right.2
  intro ha
  simp only [hazard, mem_union, mem_moving, not_or, not_not] at ha
  have hy : put x j a ∈ roots f L R i := by
    rw [mem_roots, put_of_ne _ hne.symm, swap _ hne, ha.1, ha.2]
    exact mem_roots.1 hx
  have hb := branch_of_mem (x := x) (j := j) hy (fun r hr => put_of_ne x (Fin.ne_of_val_ne (Nat.ne_of_lt hr)) a)
  rwa [put_self] at hb

private theorem slot_counts (hq : 2 ≤ q) (hx : x ∈ roots f L R i) (j : Fin n) :
    1 ≤ (choices f L R i x j).card ∧
    2*q ≤ (branches (roots f L R i) x j).card + (choices f L R i x j).card +
      charge f R i x j := by
  have hb := count_pos ⟨_, own_branch hx j⟩
  have hh : (hazard f R i x j).card ≤ (moving f x j).card + (moving f (put x i (R i)) j).card :=
    card_union_le _ _
  have hp := Nat.le_trans (by decide +kernel : 1 ≤ 2) hq
  by_cases he : j = i
  · subst j
    rw [cover_main hx, count_fin] at hh
    simp only [choices, if_true, card_singleton, charge]
    refine ⟨Nat.le_refl _, ?_⟩
    calc
      2*q = (1+1)+(q+(q-2)) := by
        rw [Nat.two_mul, Nat.add_left_comm (1+1) q, Nat.add_sub_of_le hq]
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add_right hb 1) (Nat.add_le_add_right hh _)
  have hc := card_union_add_card_inter (branches (roots f L R i) x j) (hazard f R i x j)
  rw [cover_aux hx he, count_fin] at hc
  let c := (branches (roots f L R i) x j ∩ hazard f R i x j).card
  have hm : q+c ≤ (branches (roots f L R i) x j).card +
      ((moving f x j).card+(moving f (put x i (R i)) j).card) :=
    Nat.le_trans (Nat.le_of_eq hc) (Nat.add_le_add_left hh _)
  have hd : 1 ≤ (choices f L R i x j).card ∧ q ≤ c+(choices f L R i x j).card := by
    by_cases e : c = 0
    · rw [choices,if_neg he,if_pos e,count_fin,e,Nat.zero_add]
      exact ⟨hp,Nat.le_refl _⟩
    rw [choices,if_neg he,if_neg e,count_omit (mem_univ _),count_fin]
    refine ⟨Nat.sub_pos_of_lt hq,?_⟩
    exact Nat.le_trans (Nat.le_of_eq (Nat.add_sub_of_le hp).symm)
      (Nat.add_le_add_right (Nat.pos_of_ne_zero e) _)
  refine ⟨hd.1, ?_⟩
  rw [charge, if_neg he, Nat.add_zero, Nat.two_mul, Nat.add_right_comm]
  exact Nat.le_trans (Nat.add_le_add_left hd.2 q)
    (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ _ _).symm) (Nat.add_le_add_right hm _))

theorem per_slot (hq : 2 ≤ q) (hx : x ∈ roots f L R i) (j : Fin n) :
    q^(2*(q-1)) ≤
    ((branches (roots f L R i) x j).card * (choices f L R i x j).card)^(q-1) *
      q^(charge f R i x j) := by
  have hq' (A : Finset (Fin q)) : A.card ≤ q := by
    simpa only [count_fin] using count_mono (subset_univ A)
  obtain ⟨ht,hc⟩ := slot_counts hq hx j
  exact slot_bound hq (count_pos ⟨_, own_branch hx j⟩) (hq' _) ht (hq' _) hc

theorem charge_bound (f : Word (Fin n) q → Y) (R : Word (Fin n) q) (i : Fin n)
    (x : Word (Fin n) q) :
    tally univ (charge f R i x) ≤ 2 * sensitivity f + (q-2) := by
  unfold charge
  rw [tally_plus, tally_plus, degree_sum, degree_sum, count_point (mem_univ i), Nat.two_mul]
  exact Nat.add_le_add_right (Nat.add_le_add (le_sensitivity f _) (le_sensitivity f _)) _

end Hamming

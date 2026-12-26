-- SPDX-License-Identifier: Apache-2.0
import Hamming.Model
import Hamming.Testable

/-! A branching product bound for arbitrarily weighted finite words. -/

namespace Hamming
open Finset

variable {n q : ℕ}

noncomputable def node (U : Finset (Word (Fin n) q)) (x : Word (Fin n) q) (k : ℕ) :=
  U.filter fun z => ∀ r : Fin n, r.val < k → z r = x r

noncomputable def branches (U : Finset (Word (Fin n) q)) (x : Word (Fin n) q) (j : Fin n) :=
  rangeOn (node U x j.val) fun z => z j

variable {U : Finset (Word (Fin n) q)} {x y : Word (Fin n) q} {k : ℕ}

theorem mem_node : y ∈ node U x k ↔ y ∈ U ∧ ∀ r : Fin n, r.val < k → y r = x r :=
  mem_filter

theorem node_self (hx : x ∈ U) (k : ℕ) : x ∈ node U x k :=
  mem_node.2 ⟨hx, fun _ _ => rfl⟩

theorem node_eq (hy : y ∈ node U x k) : node U y k = node U x k := by
  ext z
  rw [mem_node, mem_node]
  have h := (mem_node.1 hy).2
  exact and_congr_right fun _ =>
    ⟨fun hz i hi => (hz i hi).trans (h i hi), fun hz i hi => (hz i hi).trans (h i hi).symm⟩

theorem own_branch (hx : x ∈ U) (j : Fin n) : x j ∈ branches U x j :=
  in_range _ (node_self hx _)

theorem branch_of_mem {j : Fin n} (hy : y ∈ U) (hp : ∀ r, r < j → y r = x r) :
    y j ∈ branches U x j :=
  in_range _ (mem_node.2 ⟨hy, hp⟩)

private theorem child (j : Fin n) (hy : y ∈ node U x j.val) :
    node U y (j.val + 1) = (node U x j.val).filter fun z => z j = y j := by
  rw [← node_eq hy]
  ext z
  rw [mem_filter, mem_node, mem_node]
  constructor
  · rintro ⟨hz, h⟩
    exact ⟨⟨hz, fun i hi => h i (Nat.lt_succ_of_lt hi)⟩, h j (Nat.lt_succ_self _)⟩
  · rintro ⟨⟨hz, h⟩, he⟩
    refine ⟨hz, fun i hi => ?_⟩
    by_cases hij : i = j
    · subst i; exact he
    exact h i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun h' => hij (Fin.ext h')))

private theorem low_child {α : Type} (V : Finset α) (hv : V.Nonempty)
    (g : α → Fin q) (L : α → ℕ) :
    ∃ y ∈ V, (rangeOn V g).card * tally (V.filter (fun z => g z = g y)) L ≤ tally V L := by
  let cost := fun a => tally (V.filter (fun z => g z = a)) L
  have hv' : (rangeOn V g).Nonempty := by
    obtain ⟨v,hv⟩ := hv
    exact ⟨_, in_range g hv⟩
  obtain ⟨a,ha,hmin⟩ := pick_min cost hv'
  obtain ⟨y,hy,rfl⟩ := mem_range.1 ha
  refine ⟨y,hy,?_⟩
  have hc (a : Fin q) :
      cost a = tally V (fun z => if a = g z then L z else 0) := by
    unfold cost
    rw [tally_filter]
    exact tally_congr fun z _ => by simp only [eq_comm]
  calc
    _ = tally (rangeOn V g) (fun _ => cost (g y)) := (tally_const _ _).symm
    _ ≤ tally (rangeOn V g) cost := tally_le hmin
    _ = tally (rangeOn V g) (fun a => tally V (fun z => if a = g z then L z else 0)) :=
      tally_congr fun a _ => hc a
    _ = _ := by
      rw [tally_swap]
      exact tally_congr (fun z hz => count_point (in_range g hz) _)

private theorem descend (U : Finset (Word (Fin n) q)) (L : Word (Fin n) q → ℕ)
    (m k : ℕ) (hm : k+m=n) (u : Word (Fin n) q) (hu : u ∈ U) :
    ∃ x ∈ node U u k,
      times (univ.filter (fun j : Fin n => k ≤ j.val)) (fun j => (branches U x j).card) * L x ≤
        tally (node U u k) L := by
  induction m generalizing k u with
  | zero =>
    have he : univ.filter (fun j : Fin n => k ≤ j.val) = ∅ := by
      apply eq_empty_of_forall_not_mem
      intro j hh
      exact Nat.not_le_of_lt j.isLt ((show k = n from hm) ▸ (mem_filter.1 hh).2 : n ≤ j.val)
    refine ⟨u, node_self hu _, ?_⟩
    rw [he, times_nil, Nat.one_mul]
    exact single_tally L (node_self hu k)
  | succ m ih =>
    have ht : k+1+m=n := by rw [Nat.add_right_comm]; exact hm
    let j : Fin n := ⟨k, Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq ht)⟩
    have hj : j.val = k := rfl
    obtain ⟨y, hy, hb⟩ := low_child (node U u k) ⟨u, node_self hu k⟩ (fun z => z j) L
    obtain ⟨x, hx, hs⟩ := ih (k+1) ht y (mem_node.1 hy).1
    have hc : node U y (k+1) = (node U u k).filter (fun z => z j = y j) :=
      child j hy
    rw [hc] at hx hs
    have hx' := (mem_filter.1 hx).1
    refine ⟨x, hx', ?_⟩
    have he : univ.filter (fun i : Fin n => k ≤ i.val) =
        insert j (univ.filter fun i : Fin n => k+1 ≤ i.val) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · intro h
        rcases Nat.eq_or_lt_of_le h with e|e
        · exact Or.inl (Fin.ext e.symm)
        exact Or.inr e
      rintro (h|h)
      · subst i; exact Nat.le_refl _
      exact Nat.le_trans (Nat.le_succ k) h
    have hn : j ∉ univ.filter (fun i : Fin n => k+1 ≤ i.val) := by
      exact fun h => Nat.lt_irrefl _ (mem_filter.1 h).2
    have he' : branches U x j = rangeOn (node U u k) (fun z => z j) := by
      unfold branches
      rw [hj, node_eq hx']
    rw [he, times_add hn, Nat.mul_assoc, he']
    exact Nat.le_trans (Nat.mul_le_mul_left _ hs) hb

theorem prefix_cost (hU : U.Nonempty) (L : Word (Fin n) q → ℕ) :
    ∃ x ∈ U, times univ (fun j => (branches U x j).card) * L x ≤ tally U L := by
  obtain ⟨u, hu⟩ := hU
  simpa [node] using descend U L n 0 (Nat.zero_add n) u hu

end Hamming

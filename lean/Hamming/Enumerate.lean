-- SPDX-License-Identifier: Apache-2.0
import Hamming.Gather

/-! Explicit enumerations for finite index sets. -/

namespace Hamming
open Finset

noncomputable def fins : (n : ℕ) → Finset (Fin n) :=
  Nat.rec (motive := fun n => Finset (Fin n)) ∅
    (fun _ s => insert 0 (s.map ⟨Fin.succ,fun _ _ h => Fin.succ_inj.1 h⟩))

private theorem fins_add (n : ℕ) : fins (n+1) =
    insert 0 ((fins n).map ⟨Fin.succ,fun _ _ h => Fin.succ_inj.1 h⟩) := rfl

theorem mem_fins {n : ℕ} (i : Fin n) : i ∈ fins n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [fins_add]
    refine Fin.cases (mem_insert_self _ _) (fun j => ?_) i
    exact mem_insert_of_mem (mem_map.2 ⟨j, ih j, rfl⟩)

noncomputable def finType (n : ℕ) : Fintype (Fin n) := ⟨fins n, mem_fins⟩

attribute [scoped instance] finType

@[simp] theorem count_fin (n : ℕ) : (univ : Finset (Fin n)).card = n := by
  change (fins n).card = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fins_add, card_insert_of_not_mem, card_map, ih]
    intro h
    obtain ⟨i,_,hh⟩ := mem_map.1 h
    exact Fin.succ_ne_zero i hh

variable {α β : Type}

noncomputable def optType [Fintype α] [DecidableEq α] : Fintype (Option α) :=
  ⟨insert none ((univ : Finset α).map ⟨some,fun _ _ h => Option.some.inj h⟩),
   fun i => by
     cases i with
     | none => exact mem_insert_self _ _
     | some a => exact mem_insert_of_mem (mem_map.2 ⟨a,mem_univ _,rfl⟩)⟩

attribute [scoped instance] optType

@[simp] theorem count_opt [Fintype α] [DecidableEq α] :
    (univ : Finset (Option α)).card = (univ : Finset α).card + 1 := by
  change (insert none ((univ : Finset α).map ⟨some,fun _ _ h => Option.some.inj h⟩)).card = _
  rw [card_insert_of_not_mem, card_map]
  intro h
  obtain ⟨i,_,hh⟩ := mem_map.1 h
  exact Option.noConfusion hh

variable [DecidableEq α] [DecidableEq β]

noncomputable def rectangle (s : Finset α) (t : Finset β) :=
  gather s fun i => t.map ⟨Prod.mk i,fun _ _ h => (Prod.mk.inj h).2⟩

theorem mem_rectangle {s : Finset α} {t : Finset β} {p : α × β} :
    p ∈ rectangle s t ↔ p.1 ∈ s ∧ p.2 ∈ t := by
  rw [rectangle, mem_gather]
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨b,hb,rfl⟩ := mem_map.1 h
    exact ⟨ha,hb⟩
  exact fun h => ⟨p.1,h.1,mem_map.2 ⟨p.2,h.2,rfl⟩⟩

omit [DecidableEq α] [DecidableEq β] in
theorem tally_map (s : Finset α) (g : α ↪ β) (f : β → ℕ) :
    tally (s.map g) f = tally s (fun i => f (g i)) := by
  letI : Std.Commutative Nat.add := ⟨Nat.add_comm⟩
  letI : Std.Associative Nat.add := ⟨Nat.add_assoc⟩
  exact fold_map (op := Nat.add)

theorem tally_rectangle (s : Finset α) (t : Finset β) (f : α × β → ℕ) :
    tally (rectangle s t) f = tally s (fun i => tally t (fun j => f (i,j))) := by
  unfold rectangle
  rw [tally_gather]
  · exact tally_congr fun i _ => tally_map _ _ _
  intro i _ j _ p hi hj
  obtain ⟨a,_,he⟩ := mem_map.1 hi
  obtain ⟨b,_,he'⟩ := mem_map.1 hj
  exact (Prod.mk.inj (he.trans he'.symm)).1

theorem count_rectangle (s : Finset α) (t : Finset β) :
    (rectangle s t).card = s.card * t.card := by
  simpa only [tally_const, Nat.mul_one] using tally_rectangle s t (fun _ => 1)

variable [Fintype α] [Fintype β]

noncomputable def prodType : Fintype (α × β) :=
  ⟨rectangle univ univ, fun _ => mem_rectangle.2 ⟨mem_univ _,mem_univ _⟩⟩

attribute [scoped instance] prodType

theorem tally_pairs (f : α × β → ℕ) :
    tally univ f = tally univ (fun i => tally univ (fun j => f (i,j))) :=
  tally_rectangle _ _ _

@[simp] theorem count_prod :
    (univ : Finset (α × β)).card = (univ : Finset α).card * (univ : Finset β).card :=
  count_rectangle _ _

noncomputable def sumType : Fintype (α ⊕ β) :=
  ⟨((univ : Finset α).map ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩) ∪
   ((univ : Finset β).map ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩),fun i => by
      cases i with
      | inl a => exact mem_union.2 (.inl (mem_map.2 ⟨a,mem_univ _,rfl⟩))
      | inr b => exact mem_union.2 (.inr (mem_map.2 ⟨b,mem_univ _,rfl⟩))⟩

attribute [scoped instance] sumType

@[simp] theorem count_sum :
    (univ : Finset (α ⊕ β)).card = (univ : Finset α).card + (univ : Finset β).card := by
  unfold univ
  simp only [sumType]
  rw [count_union, card_map, card_map]
  · rfl
  intro p h h'
  obtain ⟨a,_,rfl⟩ := mem_map.1 h
  obtain ⟨b,_,e⟩ := mem_map.1 h'
  exact Sum.noConfusion e

end Hamming

-- SPDX-License-Identifier: Apache-2.0
import Hamming.Select

/-! Families of finite sets. Count a disjoint union by its fibres. -/

namespace Hamming
open Finset

variable {α β : Type} {s t : Finset α} {a : α}

theorem tally_union [DecidableEq α] (h : ∀ i ∈ s, i ∉ t) (f : α → ℕ) :
    tally (s ∪ t) f = tally s f + tally t f := by
  have he : (s ∪ t).filter (fun i => i ∈ s) = s := by
    ext i
    rw [mem_filter,mem_union]
    exact ⟨And.right,fun hi => ⟨.inl hi,hi⟩⟩
  have he' : (s ∪ t).filter (fun i => i ∉ s) = t := by
    ext i
    rw [mem_filter,mem_union]
    exact ⟨fun p => p.1.resolve_left p.2,fun hi => ⟨.inr hi, fun hh => h i hh hi⟩⟩
  calc
    _ = tally ((s ∪ t).filter (fun i => i ∈ s)) f +
        tally ((s ∪ t).filter (fun i => i ∉ s)) f := by
      rw [tally_filter, tally_filter, ← tally_plus]
      exact tally_congr fun i _ => by by_cases hi : i ∈ s <;> simp [hi]
    _ = _ := by rw [he,he']

theorem count_union [DecidableEq α] (h : ∀ i ∈ s, i ∉ t) :
    (s ∪ t).card = s.card + t.card := by
  simpa only [tally_const, Nat.mul_one] using tally_union h (fun _ => 1)

local instance [DecidableEq β] : Std.Commutative (fun s t : Finset β => s ∪ t) :=
  ⟨fun _ _ => Finset.ext fun _ => mem_union.trans (or_comm.trans mem_union.symm)⟩

local instance [DecidableEq β] : Std.Associative (fun s t : Finset β => s ∪ t) :=
  ⟨fun _ _ _ => Finset.ext fun _ => by simp only [mem_union, or_assoc]⟩

variable [DecidableEq β]

noncomputable def gather (s : Finset α) (G : α → Finset β) :=
  s.fold (fun s t : Finset β => s ∪ t) ∅ G

theorem gather_step [DecidableEq α] (ha : a ∉ s) (G : α → Finset β) :
    gather (insert a s) G = G a ∪ gather s G :=
  fold_insert (op := fun s t : Finset β => s ∪ t) ha

theorem mem_gather {G : α → Finset β} {b : β} :
    b ∈ gather s G ↔ ∃ i ∈ s, b ∈ G i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gather]
  | @insert a s ha ih =>
    rw [gather_step ha, mem_union, ih]
    constructor
    · rintro (h|⟨i,hi,h⟩)
      · exact ⟨a,mem_insert_self _ _,h⟩
      exact ⟨i,mem_insert_of_mem hi,h⟩
    · rintro ⟨i,hi,h⟩
      rcases mem_insert.1 hi with e|e
      · subst i; exact Or.inl h
      exact Or.inr ⟨i,e,h⟩

theorem tally_gather (G : α → Finset β) (f : β → ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, ∀ b ∈ G i, b ∈ G j → i = j) :
    tally (gather s G) f = tally s (fun i => tally (G i) f) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    have hd : ∀ b ∈ G a, b ∉ gather s G := by
      intro b hb he
      obtain ⟨j,hj,h'⟩ := mem_gather.1 he
      have eq := h a (mem_insert_self _ _) j (mem_insert_of_mem hj) b hb h'
      exact ha (eq.symm ▸ hj)
    rw [gather_step ha, tally_union hd, tally_add ha]
    rw [ih fun i hi j hj => h _ (mem_insert_of_mem hi) _ (mem_insert_of_mem hj)]

theorem count_gather (G : α → Finset β)
    (h : ∀ i ∈ s, ∀ j ∈ s, ∀ b ∈ G i, b ∈ G j → i = j) :
    (gather s G).card = tally s (fun i => (G i).card) := by
  simpa only [tally_const, Nat.mul_one] using tally_gather G (fun _ => 1) h

noncomputable def rangeOn (s : Finset α) (g : α → β) := gather s fun i => {g i}

theorem mem_range {g : α → β} {b : β} :
    b ∈ rangeOn s g ↔ ∃ i ∈ s, g i = b := by
  simp only [rangeOn, mem_gather, mem_singleton, eq_comm]

theorem in_range (g : α → β) (ha : a ∈ s) : g a ∈ rangeOn s g :=
  mem_range.2 ⟨a,ha,rfl⟩

theorem count_range {g : α → β} (h : ∀ i ∈ s, ∀ j ∈ s, g i = g j → i = j) :
    (rangeOn s g).card = s.card := by
  unfold rangeOn
  rw [count_gather, show tally s (fun i => ({g i} : Finset β).card) = s.card by
    simp only [card_singleton, tally_const, Nat.mul_one]]
  intro i hi j hj b hi' hj'
  exact h i hi j hj ((mem_singleton.1 hi').symm.trans (mem_singleton.1 hj'))

theorem count_inject {t : Finset β} (g : α → β) (hm : ∀ i ∈ s, g i ∈ t)
    (h : ∀ i ∈ s, ∀ j ∈ s, g i = g j → i = j) : s.card ≤ t.card := by
  rw [← count_range h]
  apply count_mono
  intro b hb
  obtain ⟨i,hi,rfl⟩ := mem_range.1 hb
  exact hm _ hi

end Hamming

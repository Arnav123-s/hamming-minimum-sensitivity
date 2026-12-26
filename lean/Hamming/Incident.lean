-- SPDX-License-Identifier: Apache-2.0
import Hamming.Tickets

/-! A selected edge eliminates an entire prefix class for the same symbol pair. -/

namespace Hamming
open Finset

variable {n q : ℕ} {Y : Type*} [DecidableEq Y]
variable (f : Word (Fin n) q → Y) (L R T : Word (Fin n) q)

noncomputable def incident (i : Fin n) (u : Word (Fin n) q) : Prop :=
  ∃ x ∈ roots f L R i, T ∈ tickets f L R i x ∧ (u = x ∨ u = put x i (R i))

noncomputable def flat (i : Fin n) (u : Word (Fin n) q) : Prop :=
  f (put u i (L i)) = f (put u i (R i))

variable {f L R T} {i j : Fin n} {x u v z : Word (Fin n) q}

theorem normalize (hx : x ∈ roots f L R i) (hu : u = x ∨ u = put x i (R i)) :
    put u i (L i) = x := by
  have h := (mem_roots.1 hx).1
  rcases hu with rfl|rfl
  · rw [← h, put_same]
  · rw [put_twice, ← h, put_same]

theorem incident.active (hu : incident f L R T i u) : T i = L i := by
  obtain ⟨_, _, ht, _⟩ := hu
  exact ticket_active ht

theorem incident.pair (hu : incident f L R T i u) : ¬flat f L R i u := by
  obtain ⟨x,hx,_,he⟩ := hu
  have hh := normalize hx he
  unfold flat
  have hr : put u i (R i) = put x i (R i) := by
    calc
      _ = put (put u i (L i)) i (R i) := (put_twice _ _ _ _).symm
      _ = _ := by rw [hh]
  rw [hh, hr]
  exact (mem_roots.1 hx).2.symm

theorem incident.other (hu : incident f L R T i u) :
    ∃ a, f (put u i a) ≠ f u ∧
      ∀ z : Word (Fin n) q, z i = u i → flat f L R i z → f (put z i a) = f z := by
  obtain ⟨x,hx,_,he⟩ := hu
  obtain ⟨hl,hd⟩ := mem_roots.1 hx
  rcases he with rfl|rfl
  · refine ⟨R i, hd, fun z hz eq => ?_⟩
    unfold flat at eq
    rw [← eq, ← hl, ← hz, put_same]
  · refine ⟨L i, ?_, fun z hz eq => ?_⟩
    · rw [put_twice, ← hl, put_same]
      exact hd.symm
    · rw [put_self] at hz
      unfold flat at eq
      rw [eq, ← hz, put_same]

theorem incident.excludes (hu : incident f L R T j u) (hij : i ≠ j) (ha : T i = L i)
    (hc : f (put u i (z i)) ≠ f u) (hp : ∀ r, r < i → r ≠ j → z r = u r) :
    flat f L R j z := by
  obtain ⟨x, hx, ht, he⟩ := hu
  have hr := normalize hx he
  by_contra h
  have hz : put z j (L j) ∈ roots f L R j := by
    rw [mem_roots, put_self, put_twice]
    exact ⟨rfl, Ne.symm h⟩
  have hb : z i ∈ branches (roots f L R j) x i := by
    have hh : ∀ r, r < i → put z j (L j) r = x r := by
      intro r hri
      rw [← hr]
      by_cases e : r = j
      · subst r; simp
      rw [put_of_ne _ e, put_of_ne _ e, hp r hri e]
    have b := branch_of_mem (j := i) hz hh
    rwa [put_of_ne _ hij] at b
  apply ticket_avoid ht hij ha hb
  rw [hazard, mem_union, mem_moving, mem_moving]
  rcases he with rfl|rfl
  · exact Or.inl hc
  · exact Or.inr hc

end Hamming

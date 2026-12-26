-- SPDX-License-Identifier: Apache-2.0
import Hamming.Owner

/-! For a fixed mask send each selected edge to one of its largest-label
endpoints. Endpoints determine labels, and labels determine roots. -/

namespace Hamming
open Finset

variable {n q : ℕ} {Y : Type*} [DecidableEq Y]
variable (f : Word (Fin n) q → Y) (L R T : Word (Fin n) q)

noncomputable def mass (i : Fin n) :=
  tally (roots f L R i) fun x => (tickets f L R i x).card

private noncomputable def selected :=
  univ.filter fun p : Fin n × Word (Fin n) q =>
    p.2 ∈ roots f L R p.1 ∧ T ∈ tickets f L R p.1 p.2

private theorem selected_spec {p : Fin n × Word (Fin n) q} (hp : p ∈ selected f L R T) :
    ∃ u, put u p.1 (L p.1) = p.2 ∧ incident f L R T p.1 u ∧
      ∀ j, incident f L R T j u → j ≤ p.1 := by
  obtain ⟨hx,ht⟩ := (mem_filter.1 hp).2
  obtain ⟨u,hu,hm⟩ := owner_exists hx ht
  exact ⟨u, normalize hx hu, ⟨_,hx,ht,hu⟩, hm⟩

theorem word_card (n q : ℕ) : (univ : Finset (Word (Fin n) q)).card = q^n := by
  simp only [Word, count_fun, count_fin]

private theorem per_mask :
    (selected f L R T).card ≤ q^n := by
  let owner := fun p : Fin n × Word (Fin n) q =>
    if h : p ∈ selected f L R T then (selected_spec f L R T h).choose else p.2
  have ho (p) (hp : p ∈ selected f L R T) :
      put (owner p) p.1 (L p.1) = p.2 ∧ incident f L R T p.1 (owner p) ∧
      ∀ j, incident f L R T j (owner p) → j ≤ p.1 := by
    simp only [owner, dif_pos hp]
    exact (selected_spec f L R T hp).choose_spec
  rw [← word_card n q]
  refine count_inject owner (fun _ _ => mem_univ _) ?_
  intro p hp r hr he
  obtain ⟨xp, ep, mp⟩ := ho p hp
  obtain ⟨xr, er, mr⟩ := ho r hr
  rw [he] at xp ep mp
  have hl : p.1 = r.1 := Fin.ext (Nat.le_antisymm (mr _ ep) (mp _ er))
  rw [hl] at xp
  exact Prod.ext hl (xp.symm.trans xr)

theorem capacity : tally univ (mass f L R) ≤ q^n * q^n := by
  let I := fun (i : Fin n) (x T : Word (Fin n) q) =>
    if T ∈ tickets f L R i x then 1 else 0
  have h (T : Word (Fin n) q) :
      tally univ (fun i => tally (roots f L R i) (fun x => I i x T)) ≤ q^n := by
    have he : (selected f L R T).card =
        tally univ (fun i => tally (roots f L R i) (fun x => I i x T)) := by
      unfold selected
      rw [count_filter,tally_pairs]
      apply tally_congr
      intro i _
      have hh : (univ.filter fun x => x ∈ roots f L R i) = roots f L R i := by
        ext x; simp
      have e := tally_filter univ (fun x => x ∈ roots f L R i) (fun x => I i x T)
      rw [hh] at e
      rw [e]
      simp only [I,ite_and]
    rw [← he]
    exact per_mask _ _ _ _
  calc
    _ = tally (univ : Finset (Word (Fin n) q))
        (fun T => tally univ (fun i => tally (roots f L R i) (fun x => I i x T))) := by
      rw [tally_swap (univ : Finset (Word (Fin n) q))]
      apply tally_congr
      intro i _
      rw [tally_swap]
      unfold mass
      refine tally_congr fun x _ => ?_
      have he : (univ.filter fun T => T ∈ tickets f L R i x) = tickets f L R i x := by
        ext T; simp
      exact (congrArg Finset.card he).symm.trans (count_filter _ _)
    _ ≤ tally (univ : Finset (Word (Fin n) q)) (fun _ => q^n) := tally_le fun T _ => h T
    _ = _ := by rw [tally_const, word_card]

end Hamming

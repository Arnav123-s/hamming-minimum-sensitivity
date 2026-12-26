-- SPDX-License-Identifier: Apache-2.0
import Hamming.Incident

/-! On a fixed mask every selected edge has an endpoint at which it
has largest incident label. The decisive square uses two other labels. -/

namespace Hamming
open Finset

variable {n q : ℕ} {Y : Type*} [DecidableEq Y]
variable {f : Word (Fin n) q → Y} {L R T : Word (Fin n) q}
variable {i j k : Fin n} {x u v z : Word (Fin n) q}

private theorem earlier (h : i < j) : i ≠ j := Fin.ne_of_val_ne (Nat.ne_of_lt h)

private theorem later (h : i < j) : j ≠ i := (earlier h).symm

private theorem transEarlier (h : i < j) (h' : j < k) : i < k := Nat.lt_trans h h'

private theorem between (h : i ≤ j) (h' : j < k) : i < k := Nat.lt_of_le_of_lt h h'

private theorem ordered (h : i ≠ j) : i < j ∨ j < i :=
  Nat.lt_or_gt_of_ne (fun e : i.val = j.val => h (Fin.ext e))

private theorem across (h : incident f L R T j u) (hij : i < j) (ha : T i = L i)
    (hv : ∀ r, r ≠ i → v r = u r) (hd : f v ≠ f u)
    (hs : ∀ r, r ≤ i → z r = v r) : flat f L R j z := by
  have he : put u i (z i) = v := by
    funext r
    by_cases hr : r = i
    · subst r; rw [put_self, hs _ (Nat.le_refl _)]
    rw [put_of_ne _ hr, hv _ hr]
  apply h.excludes (earlier hij) ha
  · rwa [he]
  · exact fun r hr _ => (hs _ (Nat.le_of_lt hr)).trans (hv r (earlier hr))

private theorem double_flat (hu : incident f L R T i u) (hv : incident f L R T i v)
    (hj : incident f L R T j u) (hk : incident f L R T k v)
    (hjk : j ≠ k) (he : ∀ r, r ≠ i → v r = u r)
    {a b : Fin q} (ha : f (put u j a) ≠ f u) (hb : f (put v k b) ≠ f v)
    (hij : i < j) (hik : i < k) :
    flat f L R i (put (put u j a) k b) := by
  rcases ordered hjk with h|h
  · apply hu.excludes (later hij) hj.active
    · rwa [put_of_ne _ hjk, put_self]
    · intro r hr _
      rw [put_of_ne _ (earlier (transEarlier hr h)), put_of_ne _ (earlier hr)]
  · apply hv.excludes (later hik) hk.active
    · rw [put_self]
      exact hb
    · intro r hr hri
      rw [put_of_ne _ (earlier hr), put_of_ne _ (earlier (transEarlier hr h)), he _ hri]

theorem owner_exists (hx : x ∈ roots f L R i) (ht : T ∈ tickets f L R i x) :
    ∃ u, (u = x ∨ u = put x i (R i)) ∧ ∀ j, incident f L R T j u → j ≤ i := by
  let y := put x i (R i)
  have hl := (mem_roots.1 hx).1
  have hd : f y ≠ f x := (mem_roots.1 hx).2
  have hi := ticket_active ht
  have he (r : Fin n) (hr : r ≠ i) : y r = x r := put_of_ne _ hr _
  have he' (r : Fin n) (hr : r ≠ i) : x r = y r := (he r hr).symm
  have hu : incident f L R T i x := ⟨x,hx,ht, Or.inl rfl⟩
  have hv : incident f L R T i y := ⟨x,hx,ht, Or.inr rfl⟩
  rcases Classical.em (∀ j, incident f L R T j x → j ≤ i) with hu'|hu'
  · exact ⟨x, Or.inl rfl, hu'⟩
  rcases Classical.em (∀ k, incident f L R T k y → k ≤ i) with hv'|hv'
  · exact ⟨y, Or.inr rfl, hv'⟩
  exfalso
  obtain ⟨j, hj'⟩ := Classical.not_forall.mp hu'
  obtain ⟨k, hk'⟩ := Classical.not_forall.mp hv'
  obtain ⟨hj, hjn⟩ := _root_.not_imp.mp hj'
  obtain ⟨hk, hkn⟩ := _root_.not_imp.mp hk'
  have hij : i < j := Nat.lt_of_not_ge hjn
  have hik : i < k := Nat.lt_of_not_ge hkn
  have fij := across hj hij hi he hd (z := y) (fun _ _ => rfl)
  have fik := across hk hik hi he' hd.symm (z := x) (fun _ _ => rfl)
  have hjk : j ≠ k := by
    intro h
    subst k
    exact hk.pair fij
  obtain ⟨a,ha,hja⟩ := hj.other
  obtain ⟨b,hb,hkb⟩ := hk.other
  have hjy := hja y (he _ (later hij)) fij
  have hkx := hkb x (he' _ (later hik)) fik
  have sj : f (put x j a) = f y := by
    have e : flat f L R i (put x j a) := by
      apply hu.excludes (later hij) hj.active
      · rwa [put_self]
      · exact fun r hr _ => put_of_ne _ (earlier hr) _
    unfold flat at e
    rw [swap _ (later hij), swap _ (later hij), ← hl, put_same] at e
    exact e.trans hjy
  have sk : f (put y k b) = f x := by
    have e : flat f L R i (put x k b) := by
      apply hv.excludes (later hik) hk.active
      · rwa [put_self]
      · exact fun r hr hr' => (put_of_ne _ (earlier hr) _).trans (he' _ hr')
    unfold flat at e
    rw [swap _ (later hik), swap _ (later hik), ← hl, put_same] at e
    exact e.symm.trans hkx
  have dj : f (put (put y k b) j a) = f (put y k b) := by
    apply hja
    · rw [put_of_ne _ hjk, he _ (later hij)]
    · exact across hj hij hi he hd fun r hr => put_of_ne _ (earlier (between hr hik)) _
  have dk : f (put (put x j a) k b) = f (put x j a) := by
    apply hkb
    · rw [put_of_ne _ hjk.symm, he' _ (later hik)]
    · exact across hk hik hi he' hd.symm fun r hr =>
        put_of_ne _ (earlier (between hr hij)) _
  have e := double_flat hu hv hj hk hjk he ha hb hij hik
  unfold flat at e
  rw [swap _ (later hik), swap _ (later hij),
      swap _ (later hik), swap _ (later hij), ← hl, put_same] at e
  rw [swap _ hjk.symm] at dj
  exact hd (sj.symm.trans (dk.symm.trans (e.trans (dj.trans sk))))

end Hamming

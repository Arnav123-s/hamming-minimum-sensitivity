-- SPDX-License-Identifier: Apache-2.0
import Hamming.Model
import Hamming.Testable

/-! Five binary edges on a proper induced domain. At every represented
vertex we count replacements whose target is also present and oppositely colored. -/

namespace Hamming.Checks
open Finset

noncomputable def site (i : Fin 5) (b : Fin 2) : Word (Fin 5) 2 :=
  fun j => if j = i then b else if j = i + 2 ∨ j = i + 3 then 1 else 0

noncomputable def inDomainChanges (i : Fin 5) (b : Fin 2) : Finset (Fin 5 × Fin 2) :=
  univ.filter fun p => ∃ (j : Fin 5) (c : Fin 2), c ≠ b ∧
    put (site i b) p.1 p.2 = site j c

set_option maxHeartbeats 20000000

theorem distinct_sites : ∀ (i j : Fin 5) (b c : Fin 2),
    site i b = site j c → i = j ∧ b = c := by decide +kernel

theorem all_sites_essential : ∀ i : Fin 5, put (site i 0) i 1 = site i 1 := by
  decide +kernel

theorem need_full_cube :
    (∀ (i : Fin 5) (b : Fin 2), (inDomainChanges i b).card = 1) ∧
    ¬ (5 : ℕ)^(2-1 : ℕ) ≤ 2^(2*1+(2-2) : ℕ) := by decide +kernel

end Hamming.Checks

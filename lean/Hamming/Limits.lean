-- SPDX-License-Identifier: Apache-2.0
import Hamming.Universal
import Hamming.Checksum

/-! Negative controls on the address construction. -/

namespace Hamming.Checks
open Switch

theorem no_empty_decoder : ¬Nonempty (Address 0 2 → Fin 0) := by
  rintro ⟨d⟩
  exact Fin.elim0 (d (fun _ => 0))

theorem excessive_data :
    ¬ ∃ f : Word (Fin (4*(0+1)+61)) 2 → Bool,
      Function.Surjective f ∧ essential f ∧ sensitivity f ≤ (2-1)*(2*0+3) := by
  rintro ⟨f,_,he,hs⟩
  have h := universal (by decide +kernel) f he
  have hc : (2:ℕ)^(2*sensitivity f+(2-2)) ≤ 2^6 :=
    Nat.pow_le_pow_right (by decide +kernel) (Nat.mul_le_mul_left 2 hs)
  have hh := Nat.le_trans h hc
  exact (by decide +kernel : ¬ (4*(0+1)+61 : ℕ)^(2-1 : ℕ) ≤ 2^6) hh

end Hamming.Checks

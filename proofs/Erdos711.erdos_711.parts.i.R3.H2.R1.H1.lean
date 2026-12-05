import OMAReductions.R_Erdos711_erdos_711_parts_i_R3_H2_R1

/-!
Proof of `Erdos711.erdos_711.parts.i.R3.H2.R1.H1`.

Raising `L ^ j₁` to power `j₂` gives `(L ^ j₂) ^ j₁ ≤ (n ^ (j₂ + 1)) ^ j₁ = n ^ (j₁ * j₂ + j₁)
≤ n ^ (j₁ * j₂ + j₂) = (n ^ (j₁ + 1)) ^ j₂` (using `1 ≤ n` and `j₁ ≤ j₂`), and cancelling the
`j₂`-th power via `Nat.pow_le_pow_iff_left` (`j₂ ≠ 0`) establishes `L ^ j₁ ≤ n ^ (j₁ + 1)`.
-/

namespace OMA.P_Erdos711_erdos_711_parts_i_R3_H2_R1_H1

end OMA.P_Erdos711_erdos_711_parts_i_R3_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1.H1 := by
  intro j₁ j₂ L n hj₁ hj hn hL
  have hj₂ : j₂ ≠ 0 := by omega
  rw [← Nat.pow_le_pow_iff_left hj₂]
  have hlhs : (L ^ j₁) ^ j₂ = (L ^ j₂) ^ j₁ := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hmid : (n ^ (j₂ + 1)) ^ j₁ = n ^ (j₁ * j₂ + j₁) := by
    rw [← pow_mul]
    congr 1; ring
  have hrhs : (n ^ (j₁ + 1)) ^ j₂ = n ^ (j₁ * j₂ + j₂) := by
    rw [← pow_mul]
    congr 1; ring
  rw [hlhs, hrhs]
  calc (L ^ j₂) ^ j₁
      ≤ (n ^ (j₂ + 1)) ^ j₁ := Nat.pow_le_pow_left hL j₁
    _ = n ^ (j₁ * j₂ + j₁) := hmid
    _ ≤ n ^ (j₁ * j₂ + j₂) := Nat.pow_le_pow_right hn (by omega)

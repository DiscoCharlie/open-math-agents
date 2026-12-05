import OMAReductions.R_Erdos241_erdos_241_R2_H2_R1_H2_R1

/-!
Proof of `Erdos241.erdos_241.R2.H2.R1.H2.R1.H1`.

Because `k₁ ≤ k₂`, we have `(k₂ + 2) * (k₁ + 1) ≤ (k₁ + 2) * (k₂ + 1)`. Cubing both sides and
multiplying `(k₂ + 1) ^ 3 * a ^ 3 ≤ (k₂ + 2) ^ 3 * N` by `(k₁ + 1) ^ 3` yields
`(k₂ + 1) ^ 3 * ((k₁ + 1) ^ 3 * a ^ 3) ≤ (k₂ + 1) ^ 3 * ((k₁ + 2) ^ 3 * N)`. Cancelling the
strictly positive factor `(k₂ + 1) ^ 3` gives the claim.
-/

namespace OMA.P_Erdos241_erdos_241_R2_H2_R1_H2_R1_H1

end OMA.P_Erdos241_erdos_241_R2_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos241_erdos_241_R2_H2_R1_H2_R1.H1 := by
  intro k₁ k₂ a N hk h2
  have hcross : (k₂ + 2) * (k₁ + 1) ≤ (k₁ + 2) * (k₂ + 1) := by nlinarith
  have hcube : ((k₂ + 2) * (k₁ + 1)) ^ 3 ≤ ((k₁ + 2) * (k₂ + 1)) ^ 3 :=
    Nat.pow_le_pow_left hcross 3
  have hmul : (k₂ + 1) ^ 3 * ((k₁ + 1) ^ 3 * a ^ 3) ≤
      (k₂ + 1) ^ 3 * ((k₁ + 2) ^ 3 * N) := by
    calc (k₂ + 1) ^ 3 * ((k₁ + 1) ^ 3 * a ^ 3)
        = (k₁ + 1) ^ 3 * ((k₂ + 1) ^ 3 * a ^ 3) := by ring
      _ ≤ (k₁ + 1) ^ 3 * ((k₂ + 2) ^ 3 * N) := Nat.mul_le_mul_left _ h2
      _ = ((k₂ + 2) * (k₁ + 1)) ^ 3 * N := by ring
      _ ≤ ((k₁ + 2) * (k₂ + 1)) ^ 3 * N := Nat.mul_le_mul_right N hcube
      _ = (k₂ + 1) ^ 3 * ((k₁ + 2) ^ 3 * N) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

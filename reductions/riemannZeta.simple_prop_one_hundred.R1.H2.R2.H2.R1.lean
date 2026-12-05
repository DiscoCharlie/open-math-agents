import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R1_H2_R2

open ZetaZeros Filter MeasureTheory Set
open scoped BigOperators Topology

namespace OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R2_H2_R1

def H1 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, (1 : ℝ) / (2 : ℝ) ^ k ≤ ε) ∧
  (∀ T : ℝ, 2 ≤ T → 0 < Real.log T / (2 * Real.pi))

def H2 : Prop :=
  ∀ k : ℕ, ∀ᶠ B : ℝ in atTop, 1 ≤ B → ∀ᶠ T : ℝ in atTop,
    0 < Real.log T / (2 * Real.pi) →
    ∀ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros riemannZeta 0 T →
    let m := fun z => (analyticOrderNatAt riemannZeta z : ℝ)
    let K := fun u : ℝ => max 0 (1 - |u| * (Real.log T / (2 * Real.pi)) / B)
    (∑ z ∈ Z, ∑ w ∈ Z, m z * m w * K (w.im - z.im)) ≤ (B + (1 : ℝ) / (2 : ℝ) ^ k) * N riemannZeta 0 T

theorem main : H1 → H2 → OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R2.H2 := by
  intro h1 h2
  rcases h1 with ⟨hdyad, hLpos⟩
  intro ε hε
  rcases hdyad ε hε with ⟨k, hk⟩
  filter_upwards [h2 k, Filter.eventually_ge_atTop (1 : ℝ)] with B hB hB1
  filter_upwards [hB hB1, Filter.eventually_ge_atTop (2 : ℝ)] with T hT hT2
  intro Z hZ
  have hle := hT (hLpos T hT2) Z hZ
  have hN0 : (0 : ℝ) ≤ (N riemannZeta 0 T : ℝ) := Nat.cast_nonneg _
  exact le_trans hle (mul_le_mul_of_nonneg_right (by linarith) hN0)

end OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R2_H2_R1

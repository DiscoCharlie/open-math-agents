import OMAReductions.R_riemannZeta_distinct_prop_one_hundred_R1_H1_R1

namespace OMA.R_riemannZeta_distinct_prop_one_hundred_R1_H1_R1_H2_R1

def H1 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, (1 : ℝ) / (2 : ℝ) ^ k ≤ ε) ∧
  (∀ T : ℝ, 2 ≤ T → 0 < Real.log T / (2 * Real.pi))

def H2 : Prop :=
  ∀ u : ℝ, (1 / 2 : ℝ) ≤ u → ∀ k : ℕ, ∀ᶠ T : ℝ in Filter.atTop,
    0 < Real.log T / (2 * Real.pi) →
    ∀ Z : Finset ℂ, (Z : Set ℂ) = ZetaZeros.nontrivialZeros riemannZeta 0 T →
      let m := fun z => (analyticOrderNatAt riemannZeta z : ℝ)
      let L := Real.log T / (2 * Real.pi)
      ∃ S : Finset (ℂ × ℂ),
        (∀ p ∈ S, p.1 ∈ Z ∧ p.2 ∈ Z ∧ p.1.im < p.2.im ∧ (p.2.im - p.1.im) * L ≤ u) ∧
        ((∫ v in (0 : ℝ)..u, 1 - Real.sinc (Real.pi * v) ^ 2) - (1 : ℝ) / (2 : ℝ) ^ k) *
          (ZetaZeros.N riemannZeta 0 T : ℝ) ≤
        ∑ p ∈ S, m p.1 * m p.2

theorem main : H1 → H2 → OMA.R_riemannZeta_distinct_prop_one_hundred_R1_H1_R1.H2 := by
  intro h1 h2
  rcases h1 with ⟨hdyad, hLpos⟩
  intro u hu ε hε
  rcases hdyad ε hε with ⟨k, hk⟩
  filter_upwards [h2 u hu k, Filter.eventually_ge_atTop (2 : ℝ)] with T hT hT2
  intro Z hZ
  rcases hT (hLpos T hT2) Z hZ with ⟨S, hS, hbound⟩
  refine ⟨S, hS, le_trans ?_ hbound⟩
  have hN0 : (0 : ℝ) ≤ (ZetaZeros.N riemannZeta 0 T : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_right (by linarith) hN0

end OMA.R_riemannZeta_distinct_prop_one_hundred_R1_H1_R1_H2_R1

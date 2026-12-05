import OMAReductions.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1_H1_R1

namespace OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ q δ : ℚ, (3 / 4 : ℚ) < q → q ≤ 25 / 32 → 0 < δ → δ ≤ 2 * q - 1 →
    ∃ k : ℕ, 1 ≤ k ∧ ((1 : ℚ) / (2 : ℚ) ^ k) ≤ δ ∧
      ((1 : ℚ) / (2 : ℚ) ^ k) ≤ 2 * q - 1 ∧
      ∀ T : ℝ, 2 ≤ T →
        T ^ (2 * (1 - (q : ℝ)) + (((1 : ℚ) / (2 : ℚ) ^ k : ℚ) : ℝ)) ≤
          T ^ (2 * (1 - (q : ℝ)) + (δ : ℝ))

def H2 : Prop :=
  ∀ (q : ℚ) (k : ℕ), (3 / 4 : ℚ) < q → q ≤ 25 / 32 → 1 ≤ k →
    ((1 : ℚ) / (2 : ℚ) ^ k) ≤ 2 * q - 1 →
    ∃ M : ℕ, 1 ≤ M ∧ ∀ T : ℝ, 2 ≤ T →
      ((∑ᶠ s ∈ {s : ℂ | (q : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T},
        analyticOrderNatAt riemannZeta s : ℕ) : ℝ) ≤
        (M : ℝ) * T ^ (2 * (1 - (q : ℝ)) + (((1 : ℚ) / (2 : ℚ) ^ k : ℚ) : ℝ))

theorem main : H1 → H2 →
    OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1_H1_R1.H2 := by
  intro h1 h2
  intro q δ hq1 hq2 hδ1 hδ2
  rcases h1 q δ hq1 hq2 hδ1 hδ2 with ⟨k, hk1, _, hk_q, hpow⟩
  rcases h2 q k hq1 hq2 hk1 hk_q with ⟨M, hM, hbound⟩
  refine ⟨(M : ℝ), by positivity, fun T hT => ?_⟩
  exact le_trans (hbound T hT) (mul_le_mul_of_nonneg_left (hpow T hT) (Nat.cast_nonneg M))

end OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1_H1_R1_H2_R1

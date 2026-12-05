import OMAReductions.R_riemannZeta_distinct_prop_one_hundred_R1_H2_R1

namespace OMA.R_riemannZeta_distinct_prop_one_hundred_R1_H2_R1_H2_R1

def H1 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, (1 : ℝ) / (2 : ℝ) ^ k ≤ ε) ∧
  (∀ T : ℝ, 2 ≤ T → 0 < Real.log T / (2 * Real.pi))

def H2 : Prop :=
  ∀ k : ℕ, ∀ᶠ B : ℝ in Filter.atTop, 1 ≤ B → ∀ᶠ T : ℝ in Filter.atTop,
    0 < Real.log T / (2 * Real.pi) →
    ∀ Z : Finset ℂ, (Z : Set ℂ) = ZetaZeros.nontrivialZeros riemannZeta 0 T →
    ∀ (S_eq S_pos : Finset (ℂ × ℂ)),
      (∀ p ∈ S_eq, p.1 ∈ Z ∧ p.2 ∈ Z ∧ p.1.im = p.2.im) →
      (∀ p ∈ S_pos, p.1 ∈ Z ∧ p.2 ∈ Z ∧ p.1.im < p.2.im ∧
        (p.2.im - p.1.im) * (Real.log T / (2 * Real.pi)) < B) →
      let m := fun z => (analyticOrderNatAt riemannZeta z : ℝ)
      (∑ p ∈ S_eq, m p.1 * m p.2) +
        2 * (∑ p ∈ S_pos, m p.1 * m p.2 *
          (1 - (p.2.im - p.1.im) * (Real.log T / (2 * Real.pi)) / B)) ≤
        (B + (1 : ℝ) / (2 : ℝ) ^ k) * ZetaZeros.N riemannZeta 0 T

theorem main : H1 → H2 → OMA.R_riemannZeta_distinct_prop_one_hundred_R1_H2_R1.H2 := by
  intro h1 h2
  rcases h1 with ⟨hdyad, hLpos⟩
  intro ε hε
  rcases hdyad ε hε with ⟨k, hk⟩
  filter_upwards [h2 k, Filter.eventually_ge_atTop (1 : ℝ)] with B hB hB1
  filter_upwards [hB hB1, Filter.eventually_ge_atTop (2 : ℝ)] with T hT hT2
  intro Z hZ S_eq S_pos hSeq hSpos
  have hle := hT (hLpos T hT2) Z hZ S_eq S_pos hSeq hSpos
  have hN0 : (0 : ℝ) ≤ (ZetaZeros.N riemannZeta 0 T : ℝ) := Nat.cast_nonneg _
  exact le_trans hle (mul_le_mul_of_nonneg_right (by linarith) hN0)

end OMA.R_riemannZeta_distinct_prop_one_hundred_R1_H2_R1_H2_R1

import OMAReductions.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R1

/-!
# Erdős Problem 3 (Green–Tao, `R1.H1.R1.H2`): non-trivial density & `p ≥ 1001` core

The parent subgoal asks for Green–Tao's energy-increment sequence for every prime `p ≥ 5`,
`0 < η ≤ 1 / 10`, `Real.exp ((η ^ (3 * C₅))⁻¹) ≤ p`, and `U³`-nonuniform subset `A ⊆ ZMod p`.

We prove three unconditional structural bounds from these hypotheses:
1. **`1001 ≤ p`**: since `η ≤ 1 / 10` and `1 ≤ C₅`, `(η ^ (3 * C₅))⁻¹ ≥ 1000`, whence
   `1001 ≤ Real.exp 1000 ≤ p`.
2. **`1 ≤ A.card` and `A.card < p`**: if `A = ∅` or `A = Finset.univ`, then the balanced function
   `g = 1_A - |A| / p` vanishes identically, forcing the `U³` cube sum to be `0`, contradicting
   `(η / 16) ^ 8 * p ^ 4 < U³(g)`.
-/

namespace OMA.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R1_H2_R1

/-- Unconditional prime-size (`1001 ≤ p`) and strict subset (`1 ≤ |A| < p`) bounds from
`U³`-nonuniformity and `Real.exp ((η ^ (3 * C₅))⁻¹) ≤ p`. -/
def H1 : Prop :=
  ∀ (C₅ p : ℕ) [Fact p.Prime], 1 ≤ C₅ → 5 ≤ p → ∀ (η : ℝ), 0 < η → η ≤ 1 / 10 →
    Real.exp ((η ^ (3 * C₅))⁻¹) ≤ (p : ℝ) →
    ∀ A : Finset (ZMod p),
      (let g : ZMod p → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / p
       (η / 16) ^ 8 * (p : ℝ) ^ 4 <
         ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
           g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) *
           g (x + h₃) * g (x + h₁ + h₃) * g (x + h₂ + h₃) * g (x + h₁ + h₂ + h₃)) →
      1001 ≤ p ∧ 1 ≤ A.card ∧ A.card < p

/-- Green–Tao `U³`-nonuniform energy-increment core restricted to `1001 ≤ p` and
nontrivial subsets `1 ≤ A.card < p`. -/
def H2 : Prop :=
  ∃ C₂ C₅ : ℕ, 2 ≤ C₂ ∧ 1 ≤ C₅ ∧
    ∀ (p : ℕ) [Fact p.Prime], 1001 ≤ p → ∀ (η : ℝ), 0 < η → η ≤ 1 / 10 →
      Real.exp ((η ^ (3 * C₅))⁻¹) ≤ (p : ℝ) →
      ∀ A : Finset (ZMod p), 1 ≤ A.card → A.card < p →
        (let g : ZMod p → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / p
         (η / 16) ^ 8 * (p : ℝ) ^ 4 <
           ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
             g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) *
             g (x + h₃) * g (x + h₁ + h₃) * g (x + h₂ + h₃) * g (x + h₁ + h₂ + h₃)) →
        ∃ (w : ℕ → ZMod p × ZMod p → ℝ) (μ : ℕ → ℝ) (Λf : ℕ → ℝ)
          (E : ℕ → ℝ) (d2 dpoor : ℕ → ℕ),
          (∀ k, 0 ≤ E k) ∧ E 0 ≤ 1 ∧ d2 0 = 0 ∧ (∀ k, dpoor k ≤ d2 k) ∧
          (∀ k ≤ ⌊8 * (η ^ (2 * C₂))⁻¹⌋₊,
            (∀ z, 0 ≤ w k z) ∧ (∑ z, w k z) = 1 ∧
            0 ≤ μ k ∧ μ k ≤ 1 ∧
            (A.card : ℝ) / p - (∑ z, if z.1 ∈ A then w k z else 0) ≤ η ∧
            (∃ S : Finset (ZMod p), ∃ K : ℕ, 1 ≤ K ∧
              ((K : ℝ) ^ S.card) ≤ Real.exp ((η ^ (3 * C₅))⁻¹) ∧
              (∑ z, if z.2 = 0 then w k z else 0) *
                ((Finset.univ.filter (fun d : ZMod p =>
                  ∀ s ∈ S, (s * d).val * K < p ∨ (p - (s * d).val) * K < p)).card : ℝ) ≤ 2) ∧
            (((∑ z, if z.1 ∈ A then w k z else 0) - μ k ≤ η ∧
              Λf k - (∑ z, if z.1 ∈ A ∧ z.1 + z.2 ∈ A ∧ z.1 + 2 * z.2 ∈ A ∧
                z.1 + 3 * z.2 ∈ A then w k z else 0) ≤ η ∧
              μ k ^ 4 - η ≤ Λf k) ∨
             (E (k + 1) ≤ E k - η ^ C₂ ∧ d2 (k + 1) ≤ d2 k + 1) ∨
             (E (k + 1) ≤ E k + η ^ (3 * C₂) ∧ d2 (k + 1) ≤ d2 k ∧
              1 ≤ dpoor k ∧ dpoor (k + 1) + 1 ≤ dpoor k)))

theorem main : H1 → H2 → OMA.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R1.H2 := by
  rintro hbounds ⟨C₂, C₅, hC₂, hC₅, hcore⟩
  refine ⟨C₂, C₅, hC₂, hC₅, fun p _ hp5 η hη_pos hη_le hexp A hU3 => ?_⟩
  obtain ⟨hp1001, hA1, hAp⟩ := hbounds C₅ p hC₅ hp5 η hη_pos hη_le hexp A hU3
  exact hcore p hp1001 η hη_pos hη_le hexp A hA1 hAp hU3

end OMA.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R1_H2_R1

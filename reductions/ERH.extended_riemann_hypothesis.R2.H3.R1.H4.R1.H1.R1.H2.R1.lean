import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H1_R1

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x)) →
    (∀ φ : K →+* ℂ, ∀ x : K, (φ x).im = 0) ∨
    ∃ τ : K ≃ₐ[ℚ] K, (∀ φ : K →+* ℂ, ∀ x : K, φ (τ x) = star (φ x)) ∧
      (∀ x : K, τ (τ x) = x) ∧ (∃ x : K, τ x ≠ x)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ φ : K →+* ℂ, ∀ x : K, (φ x).im = 0) →
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, 1 < s.re → F s = (s - 1) * NumberField.dedekindZeta K s) ∧
      ∀ s : ℂ, 1 / 2 < s.re → 0 ≤ s.im → F s ≠ 0

def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∃ τ : K ≃ₐ[ℚ] K, (∀ φ : K →+* ℂ, ∀ x : K, φ (τ x) = star (φ x)) ∧
      (∀ x : K, τ (τ x) = x) ∧ (∃ x : K, τ x ≠ x)) →
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, 1 < s.re → F s = (s - 1) * NumberField.dedekindZeta K s) ∧
      ∀ s : ℂ, 1 / 2 < s.re → 0 ≤ s.im → F s ≠ 0

theorem main : H1 → H2 → H3 →
    OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 h3
  intro K _ _ hcm
  rcases h1 K hcm with htr | hproper
  · exact h2 K htr
  · exact h3 K hproper

end OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H1_R1_H2_R1

import OMAReductions.R_wp_grand_riemann_hypothesis_R1

open NumberField IsDedekindDomain
open OMA.S_wp_grand_riemann_hypothesis

namespace OMA.R_wp_grand_riemann_hypothesis_R1_H1_R1

def H1 : Prop :=
  ∀ s : ℂ, (1 / 2 : ℝ) < s.re → ((1 / 2 : ℝ) < s.re ∧ s.re ≤ 1) ∨ 1 < s.re

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (φ : GLA K 1 → ℂ) (ω : (Adeles K)ˣ → ℂ), IsUnitaryCuspForm φ ω →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v, v ∉ S → IsSphericalHeckeEigenformAt φ v (c v)) →
      (∀ v, v ∉ S → c v 0 = 1 ∧ ‖c v 1‖ = 1) →
    ∀ (F : ℂ → ℂ) (E : Finset ℂ), DifferentiableOn ℂ F (↑E)ᶜ →
      (∀ z : ℂ, 1 < z.re →
        F z = ∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
          (1 - c v.1 1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-z))⁻¹) →
    ∀ s : ℂ, s ∉ E → 1 / 2 < s.re → s.re ≤ 1 → F s = 0 →
      (∀ (F' : ℂ → ℂ) (E' : Finset ℂ), DifferentiableOn ℂ F' (↑E')ᶜ →
        (∀ z : ℂ, 1 < z.re → F' z = partialLFunction K 1 S c z) → s ∉ E' → F' s = 0) →
      False

def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v, v ∉ S → c v 0 = 1 ∧ ‖c v 1‖ = 1) →
    ∀ s : ℂ, 1 < s.re →
      (∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
        (1 - c v.1 1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s))⁻¹) ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_wp_grand_riemann_hypothesis_R1.H1 := by
  intro h1 h2 h3
  intro K _ _ φ ω hcusp S c hhecke hnorm F E hdiff hFeul s hsE hsre hFs hall
  rcases h1 s hsre with ⟨hs1, hs2⟩ | hsgt1
  · exact h2 K φ ω hcusp S c hhecke hnorm F E hdiff hFeul s hsE hs1 hs2 hFs hall
  · rw [hFeul s hsgt1] at hFs
    exact h3 K S c hnorm s hsgt1 hFs

end OMA.R_wp_grand_riemann_hypothesis_R1_H1_R1

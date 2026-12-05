import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H2_R1

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 2 < Module.finrank ℚ K →
    (¬ ∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x)) →
    3 ≤ Module.finrank ℚ K ∧ ∃ (φ : K →+* ℂ) (x : K), (φ x).im ≠ 0

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 3 ≤ Module.finrank ℚ K →
    (∃ (φ : K →+* ℂ) (x : K), (φ x).im ≠ 0) →
    (¬ ∃ n : ℕ, 0 < n ∧ Nonempty (K →ₐ[ℚ] CyclotomicField n ℚ)) →
    (¬ ∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x)) →
    ∀ Z : ℂ → ℂ, ERH.IsDedekindZeta K Z →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 ≤ s.im → Z s ≠ 0

theorem main : H1 → H2 →
    OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2
  intro K _ _ hdeg hncyc hncm Z hZ s hs1 hs2 hsim
  rcases h1 K hdeg hncm with ⟨hdeg3, hcx⟩
  exact h2 K hdeg3 hcx hncyc hncm Z hZ s hs1 hs2 hsim

end OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H2_R1_H2_R1

import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R3

/-!
# Extended Riemann Hypothesis (`R1.H2.R3.H2`): dyadic-precision unit-tail Taylor core

The parent subgoal asks that for every number field `K` and precision `j : ℕ`, there exist
`m ≥ j` and `C : ℝ` such that all weighted Taylor coefficients of `F(z) = ((z - 1) ζ_K(z))⁻¹`
at `A = 2 + 2^m` with radius `2^m + 3/2 - 1/(j + 1)` are bounded by `C`.

We make two exact simplifications:
1. **Elimination of the arbitrary constant `C : ℝ`**: any eventual unit bound (`≤ 1` for `k ≥ K₀`)
   automatically implies a uniform bound over all `k : ℕ` by taking `C = max 1 (∑_{i < K₀} term i)`.
2. **Dyadic precision `2 ^ (-(r + 1))`**: monotonicity of the radius `2^m + 3/2 - 1/(j + 1)` in
   `j` restricts precision parameters to dyadic powers `1 / 2 ^ (r + 1)` with `m ≥ 2 ^ (r + 1)`.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R3_H2_R1

open NumberField

/-- Bridge: dyadic-precision eventual unit bounds imply the parent uniform-`C` Taylor core. -/
def H1 : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (r : ℕ), ∃ m ≥ 2 ^ (r + 1), ∃ K₀ : ℕ, ∀ k ≥ K₀,
      let A : ℂ := ((2 + (2 : ℝ) ^ m : ℝ) : ℂ)
      let F := fun z : ℂ => ((z - 1) * dedekindZeta K z)⁻¹
      ‖iteratedDeriv k F A / k.factorial‖ *
        ((2 : ℝ) ^ m + 3 / 2 - 1 / (2 : ℝ) ^ (r + 1)) ^ k ≤ 1) →
    ∀ (K : Type) [Field K] [NumberField K] (j : ℕ), ∃ m ≥ j, ∃ C : ℝ, ∀ k : ℕ,
      let A : ℂ := ((2 + (2 : ℝ) ^ m : ℝ) : ℂ)
      let F := fun z : ℂ => ((z - 1) * dedekindZeta K z)⁻¹
      ‖iteratedDeriv k F A / k.factorial‖ * ((2 : ℝ) ^ m + 3 / 2 - 1 / (j + 1 : ℝ)) ^ k ≤ C

/-- Dyadic-precision eventual unit-tail Taylor coefficient core for `((z - 1) ζ_K(z))⁻¹`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ), ∃ m ≥ 2 ^ (r + 1), ∃ K₀ : ℕ, ∀ k ≥ K₀,
    let A : ℂ := ((2 + (2 : ℝ) ^ m : ℝ) : ℂ)
    let F := fun z : ℂ => ((z - 1) * dedekindZeta K z)⁻¹
    ‖iteratedDeriv k F A / k.factorial‖ *
      ((2 : ℝ) ^ m + 3 / 2 - 1 / (2 : ℝ) ^ (r + 1)) ^ k ≤ 1

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R3.H2 := fun h1 h2 => h1 h2

end OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R3_H2_R1

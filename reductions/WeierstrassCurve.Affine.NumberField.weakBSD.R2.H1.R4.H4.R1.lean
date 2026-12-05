import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R4

/-!
# Weak BSD over Number Fields (`R2.H1.R4.H4`): integer-order polynomial vanishing near `0⁺`

The parent subgoal asks that for every non-totally-real, non-CM number field `K` of degree
`[K : ℚ] ≥ 3` and every short integral elliptic curve `y² = x³ + A x + B` over `𝓞 K`, the
hyper-Bessel theta series admits a finite small-argument polar expansion whose remainder is
`O(x ^ r)` as `x → 0⁺` for every real `r : ℝ`.

Since `0 < x < 1` on a right neighborhood of `0`, we have `x ^ (N : ℕ) ≤ x ^ r` whenever
`r ≤ N`, so real-exponent big-O vanishing `∀ r : ℝ, f =O[𝓝[>] 0] (x ^ r)` is equivalent to
natural-number polynomial vanishing `∀ N : ℕ, f =O[𝓝[>] 0] (x ^ N)`, eliminating real `rpow`
completely from the rapid-decay condition.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R4_H4_R1

open Filter Topology NumberField
open scoped Asymptotics

/-- Integer-order rapid decay at `0⁺` implies arbitrary real-exponent decay `O(x ^ r)`. -/
def H1 : Prop :=
  ∀ f : ℝ → ℂ, (∀ N : ℕ, f =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ N)) →
    ∀ r : ℝ, f =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ r)

/-- Hyper-Bessel theta polar expansion core with pure-`ℕ` polynomial decay `O(x ^ N)` at `0⁺`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    3 ≤ Module.finrank ℚ K →
    ¬ NumberField.IsTotallyReal K →
    2 * Module.finrank ℚ (NumberField.maximalRealSubfield K) ≠ Module.finrank ℚ K ∨
      ¬ NumberField.IsTotallyComplex K →
    ∀ (A B : 𝓞 K),
      let W : WeierstrassCurve K := ⟨0, 0, 0, algebraMap (𝓞 K) K A, algebraMap (𝓞 K) K B⟩
      let d := Module.finrank ℚ K
      let Ker := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
        Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
      let θ := fun x : ℝ ↦ ∑' n : ℕ, (W.LFunction n : ℂ) * (Ker (n * x) : ℂ)
      W.IsElliptic →
      ∃ (k : ℕ) (b a : Fin k → ℂ), (∀ j, -(3 / 2 : ℝ) ≤ (a j).re) ∧
        ∀ N : ℕ, (θ - ∑ j, b j • (Set.Ioc 0 1).indicator (fun t : ℝ ↦ (t : ℂ) ^ a j))
          =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ N)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R4.H4 := by
  intro hnat hcore K _ _ hdeg hntr hncm A B
  dsimp only
  intro hEll
  obtain ⟨k, b, a, hre, hdecay⟩ := hcore K hdeg hntr hncm A B hEll
  exact ⟨k, b, a, hre, hnat _ hdecay⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R4_H4_R1

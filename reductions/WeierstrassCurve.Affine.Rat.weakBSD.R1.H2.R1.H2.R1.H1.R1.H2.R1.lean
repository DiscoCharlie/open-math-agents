import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R1

open scoped Topology

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], E.Δ ≠ 0) ∧
  (∀ g : ℂ → ℂ, (g 1 ≠ 0 ∨ (g 1 = 0 ∧ deriv g 1 ≠ 0)) ↔ (g 1 ≠ 0 ∨ deriv g 1 ≠ 0))

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], E.Δ ≠ 0 →
    (∃ (L g : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L ∧
      AnalyticAt ℂ g 1 ∧ (∀ᶠ z in 𝓝[≠] (1 : ℂ), L z = g z) ∧
      (g 1 ≠ 0 ∨ deriv g 1 ≠ 0)) →
    Finite E.tateShafarevich

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 E _ hcont
  rcases h1 with ⟨hΔ, hor⟩
  rcases hcont with ⟨L, g, hmero, hana, heq, hrank⟩
  exact h2 E (hΔ E) ⟨L, g, hmero, hana, heq, (hor g).mp hrank⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R1_H2_R1

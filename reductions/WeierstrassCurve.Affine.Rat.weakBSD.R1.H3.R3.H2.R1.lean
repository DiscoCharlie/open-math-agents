import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R3

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R3_H2_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.Δ ≠ 0 ∧
    ((∀ r : ℕ, LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ))
        ((3 / 2 + (1 : ℝ) / 2 ^ (r + 1) : ℝ) : ℂ)) →
      ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s)

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.Δ ≠ 0 →
    (∀ r : ℕ, LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ))
      ((3 / 2 + (1 : ℝ) / 2 ^ (r + 1) : ℝ) : ℂ)) ∧
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R3.H2 := by
  intro h1 h2 E _
  rcases h1 E with ⟨hΔ, hdyad⟩
  rcases h2 E hΔ with ⟨hLser, hAn⟩
  exact ⟨hdyad hLser, hAn⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R3_H2_R1

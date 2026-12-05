import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Filter WeierstrassCurve UpperHalfPlane
open scoped Topology

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N],
    E.Δ ≠ 0 ∧ 1 ≤ N ∧ ((E.j = 0 ∨ E.j = 1728) ∨ (E.j ≠ 0 ∧ E.j ≠ 1728))

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N],
    E.Δ ≠ 0 → 1 ≤ N → (E.j = 0 ∨ E.j = 1728) →
    ∀ (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
      ∃ a : ℕ, meromorphicOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = (a : WithTop ℤ)

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N],
    E.Δ ≠ 0 → 1 ≤ N → E.j ≠ 0 → E.j ≠ 1728 →
    ∀ (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
      ∃ a : ℕ, meromorphicOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = (a : WithTop ℤ)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3
  intro E _ N _ f hf
  rcases h1 E N with ⟨hΔ, hN1, hcm | hgen⟩
  · exact h2 E N hΔ hN1 hcm f hf
  · exact h3 E N hΔ hN1 hgen.1 hgen.2 f hf

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1

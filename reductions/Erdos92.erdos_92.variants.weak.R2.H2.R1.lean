import OMAReductions.R_Erdos92_erdos_92_variants_weak_R2

open NumberField

namespace OMA.R_Erdos92_erdos_92_variants_weak_R2_H2_R1

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
    let F := maximalRealSubfield K
    let d := Module.finrank ℚ F
    1 ≤ d ∧ (0 : ℝ) < 2 * (d : ℝ)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
    let F := maximalRealSubfield K
    let d := Module.finrank ℚ F
    1 ≤ d → (0 : ℝ) < 2 * (d : ℝ) →
    dedekindZeta_residue K ≤ dedekindZeta_residue F *
      (2 * (Real.exp 1 * Real.log (|(NumberField.discr K : ℝ)| / |(NumberField.discr F : ℝ)|) /
        (2 * (d : ℝ))) ^ d)

theorem main : H1 → H2 → OMA.R_Erdos92_erdos_92_variants_weak_R2.H2 := by
  intro h1 h2 K _ _ _
  rcases h1 K with ⟨hd, h2d⟩
  exact h2 K hd h2d

end OMA.R_Erdos92_erdos_92_variants_weak_R2_H2_R1

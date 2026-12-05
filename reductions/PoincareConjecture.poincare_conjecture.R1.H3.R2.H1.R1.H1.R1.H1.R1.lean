import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1

open Set Geometry TopologicalSpace
open scoped Manifold Topology

namespace OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [ConnectedSpace M],
    Nonempty M ∧ Infinite M

def H2 : Prop :=
  let E3 := EuclideanSpace ℝ (Fin 3)
  let isHPoly (C : Set E3) : Prop :=
    IsCompact C ∧ ∃ (k : ℕ) (l : Fin k → E3 →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
      C = {x | ∀ i, l i x ≤ c i}
  let isPA (f : E3 → E3) (s : Set E3) : Prop :=
    ∀ x ∈ s, ∃ (m : ℕ) (C : Fin m → Set E3) (A : Fin m → E3 →ᵃ[ℝ] E3),
      (∀ i, isHPoly (C i) ∧ C i ⊆ s ∧ EqOn f (A i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SecondCountableTopology M] [ChartedSpace E3 M] [ConnectedSpace M],
    Nonempty M → Infinite M →
    ∃ a : ChartedSpace E3 M,
      ∀ e ∈ a.atlas, ∀ e' ∈ a.atlas, isPA (e.symm.trans e') (e.symm.trans e').source

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2
  dsimp only [OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1.H1, H2] at h2 ⊢
  intro M _ _ _ _ _ _
  rcases h1 M with ⟨hne, hinf⟩
  exact h2 M hne hinf

end OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1

import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4

/-!
# Smooth Known-Cases Poincaré (`smooth_known_cases.R4.H4`): `{6, 12, 56}` vs `{61}` parity split

The parent subgoal handles twisted-sphere triviality (`Θ_n = 0`) uniformly across the four
dimensions `n ∈ {6, 12, 56, 61}`.

We separate the even dimensions `{6, 12, 56}` (Kervaire–Milnor / Behrens–Hill–Hopkins–Mahowald)
from the unique odd high dimension `{61}` (Wang–Xu 2017) and discharge `LocallyCompactSpace M`,
`ConnectedSpace M`, and `Nonempty M` unconditionally.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4_H4_R1

open Metric Set
open scoped Manifold ContDiff ContinuousMap

/-- Exact parity split of `{6, 12, 56, 61}` into even `{6, 12, 56}` vs odd `{61}`, plus
automatic local compactness, connectedness, and nonemptiness. -/
def H1 : Prop :=
  ∀ n : ℕ, n ∈ ({6, 12, 56, 61} : Set ℕ) →
    (n ∈ ({6, 12, 56} : Set ℕ) ∨ n = 61) ∧
    ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [SimplyConnectedSpace M],
      LocallyCompactSpace M ∧ ConnectedSpace M ∧ Nonempty M

/-- Even-dimension twisted-sphere core (`n ∈ {6, 12, 56}`). -/
def H2 : Prop :=
  ∀ n : ℕ, n ∈ ({6, 12, 56} : Set ℕ) →
    let E := EuclideanSpace ℝ (Fin n)
    let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
      [IsManifold (𝓡 n) ∞ M] [SimplyConnectedSpace M]
      [LocallyCompactSpace M] [ConnectedSpace M] [Nonempty M], M ≃ₕ S →
    ∀ h : OnePoint E ≃ₜ S, let j := fun z : E => h (z : OnePoint E)
    (∀ x, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ j x) →
    ∃ (f : S ≃ₜ M) (t : E ≃ₜ E),
      (∀ (r : ℝ), 0 ≤ r → ∀ x, t (r • x) = r • t x) ∧ (∀ x, ‖t x‖ = ‖x‖) ∧
      (∀ u, ‖u‖ = 1 → ContDiffAt ℝ ∞ t u ∧ ContDiffAt ℝ ∞ t.symm u) ∧
      (∀ x, ‖x‖ < 1 → IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (fun z => f (j (t.symm z))) x) ∧
      (∀ y, y ∉ j '' closedBall 0 (1 / 2) →
        ContMDiffAt (𝓡 n) (𝓡 n) ∞ f y ∧ ContMDiffAt (𝓡 n) (𝓡 n) ∞ f.symm (f y)) ∧
      ((¬∃ B : E ≃L[ℝ] E, ∀ u, ‖u‖ = 1 → t u = ‖B u‖⁻¹ • B u) →
        ∃ (a : E ≃ₗᵢ[ℝ] E) (A : ℝ → E ≃ E),
          (∀ s (r : ℝ), 0 ≤ r → ∀ x, A s (r • x) = r • A s x) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, ∀ u, ‖u‖ = 1 → ‖A s u‖ = 1) ∧
          (∀ u, ‖u‖ = 1 → A 0 u = a u ∧ A 1 u = t u) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, ∀ u, ‖u‖ = 1 →
            ContDiffAt ℝ ∞ (fun z : ℝ × E => A z.1 z.2) (s, u) ∧
            ContDiffAt ℝ ∞ (fun z : ℝ × E => (A z.1).symm z.2) (s, u)))

/-- Odd-dimension Wang–Xu twisted-sphere core (`n = 61`). -/
def H3 : Prop :=
  let E := EuclideanSpace ℝ (Fin 61)
  let S := sphere (0 : EuclideanSpace ℝ (Fin 62)) 1
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold (𝓡 61) ∞ M] [SimplyConnectedSpace M]
    [LocallyCompactSpace M] [ConnectedSpace M] [Nonempty M], M ≃ₕ S →
  ∀ h : OnePoint E ≃ₜ S, let j := fun z : E => h (z : OnePoint E)
  (∀ x, IsLocalDiffeomorphAt (𝓡 61) (𝓡 61) ∞ j x) →
  ∃ (f : S ≃ₜ M) (t : E ≃ₜ E),
    (∀ (r : ℝ), 0 ≤ r → ∀ x, t (r • x) = r • t x) ∧ (∀ x, ‖t x‖ = ‖x‖) ∧
    (∀ u, ‖u‖ = 1 → ContDiffAt ℝ ∞ t u ∧ ContDiffAt ℝ ∞ t.symm u) ∧
    (∀ x, ‖x‖ < 1 → IsLocalDiffeomorphAt (𝓡 61) (𝓡 61) ∞ (fun z => f (j (t.symm z))) x) ∧
    (∀ y, y ∉ j '' closedBall 0 (1 / 2) →
      ContMDiffAt (𝓡 61) (𝓡 61) ∞ f y ∧ ContMDiffAt (𝓡 61) (𝓡 61) ∞ f.symm (f y)) ∧
    ((¬∃ B : E ≃L[ℝ] E, ∀ u, ‖u‖ = 1 → t u = ‖B u‖⁻¹ • B u) →
      ∃ (a : E ≃ₗᵢ[ℝ] E) (A : ℝ → E ≃ E),
        (∀ s (r : ℝ), 0 ≤ r → ∀ x, A s (r • x) = r • A s x) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ u, ‖u‖ = 1 → ‖A s u‖ = 1) ∧
        (∀ u, ‖u‖ = 1 → A 0 u = a u ∧ A 1 u = t u) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ u, ‖u‖ = 1 →
          ContDiffAt ℝ ∞ (fun z : ℝ × E => A z.1 z.2) (s, u) ∧
          ContDiffAt ℝ ∞ (fun z : ℝ × E => (A z.1).symm z.2) (s, u)))

theorem main :
    H1 → H2 → H3 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4.H4 := by
  intro h1 h2 h3 n hn
  dsimp only
  intro M _ _ _ _ _ e h hj
  obtain ⟨hsplit, htop⟩ := h1 n hn
  obtain ⟨hLC, hConn, hNe⟩ := htop M
  rcases hsplit with heven | rfl
  · exact h2 n heven M e h hj
  · exact h3 M e h hj

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4_H4_R1

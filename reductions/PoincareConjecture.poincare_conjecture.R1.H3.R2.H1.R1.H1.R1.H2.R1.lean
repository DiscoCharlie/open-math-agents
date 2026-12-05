import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1

/-!
# 3D PL Triangulation (`R1.H3.R2.H1.R1.H1.R1.H2`): Urysohn metrizability & local compactness

The parent subgoal asks to triangulate every compact connected second-countable Hausdorff
3-manifold equipped with a piecewise-affine atlas `a : ChartedSpace E3 M`.

Every compact connected second-countable Hausdorff space automatically satisfies
`MetrizableSpace M` (Urysohn metrization), `LocallyCompactSpace M`, and `Nonempty M`.
We discharge all three structure instances unconditionally.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H2_R1

open Set Geometry Topology TopologicalSpace

/-- Automatic `MetrizableSpace`, `LocallyCompactSpace`, and `Nonempty` for compact connected
second-countable Hausdorff spaces. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SecondCountableTopology M] [ConnectedSpace M],
    MetrizableSpace M ∧ LocallyCompactSpace M ∧ Nonempty M

/-- PL triangulation core for compact connected metrizable locally compact 3-manifolds. -/
def H2 : Prop :=
  let E3 := EuclideanSpace ℝ (Fin 3)
  let isHPoly (C : Set E3) : Prop :=
    IsCompact C ∧ ∃ (k : ℕ) (l : Fin k → E3 →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
      C = {x | ∀ i, l i x ≤ c i}
  let isPA (f : E3 → E3) (s : Set E3) : Prop :=
    ∀ x ∈ s, ∃ (m : ℕ) (C : Fin m → Set E3) (A : Fin m → E3 →ᵃ[ℝ] E3),
      (∀ i, isHPoly (C i) ∧ C i ⊆ s ∧ EqOn f (A i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SecondCountableTopology M] [ConnectedSpace M]
    [MetrizableSpace M] [LocallyCompactSpace M] [Nonempty M] (a : ChartedSpace E3 M),
    (∀ e ∈ a.atlas, ∀ e' ∈ a.atlas, isPA (e.symm.trans e') (e.symm.trans e').source) →
    ∃ n : ℕ,
      let E := EuclideanSpace ℝ (Fin n)
      letI : DecidableEq E := Classical.decEq E
      ∃ K : SimplicialComplex ℝ E,
        let link (s : Finset E) := {t | t ∈ K.faces ∧ Disjoint s t ∧ s ∪ t ∈ K.faces}
        let star (p : E) := {t | t ∈ K.faces ∧ {p} ∪ t ∈ K.faces}
        let carrier (faces : Set (Finset E)) := ⋃ t ∈ faces, convexHull ℝ (t : Set E)
        K.faces.Finite ∧
        (∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4) ∧
        (∀ t ∈ K.faces, t.card = 2 → IsConnected (carrier (link t))) ∧
        (∀ t ∈ K.faces, t.card = 3 → ({q : E | {q} ∈ link t} : Set E).ncard = 2) ∧
        (∀ p : E, {p} ∈ K.faces →
          ∃ f : E → E3,
            (∀ s ∈ star p, ∃ aff : E →ᴬ[ℝ] E3,
              EqOn f aff (convexHull ℝ (s : Set E))) ∧
            InjOn f (carrier (star p)) ∧ (interior (f '' carrier (star p))).Nonempty) ∧
        Nonempty (M ≃ₜ K.space)

theorem main :
    H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 M _ _ _ _ _ a hPA
  obtain ⟨hMet, hLC, hNe⟩ := h1 M
  exact h2 M a hPA

end OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H2_R1

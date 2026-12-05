import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R1

open Bundle Manifold Set
open scoped Manifold ContDiff EuclideanGeometry Topology

namespace OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (ℝ^3) M] [SimplyConnectedSpace M],
    Nonempty M ∧ PathConnectedSpace M ∧ Infinite M

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^3) M]
    [CompactSpace M] [SecondCountableTopology M] [IsManifold (𝓡 3) ∞ M]
    [SimplyConnectedSpace M] [Nonempty M] [PathConnectedSpace M] [Infinite M],
    let V := TangentSpace (𝓡 3) (M := M)
    ∀ (o : ∀ x, Orientation ℝ (V x) (Fin 3)),
      (∀ x, ∃ t : Trivialization (ℝ^3) (π (ℝ^3) V), ∃ _ht : MemTrivializationAtlas t,
        ∃ U ∈ 𝓝 x, ∃ hU : U ⊆ t.baseSet, ∃ q : Orientation ℝ (ℝ^3) (Fin 3),
          ∀ y (hy : y ∈ U),
            Orientation.map (Fin 3) (t.continuousLinearEquivAt ℝ y (hU hy)).toLinearEquiv
              (o y) = q) →
      ∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
        ContMDiff (𝓡 3) (𝓡 3) ∞ f ∧ ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 M _ _ _ _ _ _ _
  rcases h1 M with ⟨hne, hpc, hinf⟩
  haveI := hne
  haveI := hpc
  haveI := hinf
  exact h2 M

end OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R1_H2_R1

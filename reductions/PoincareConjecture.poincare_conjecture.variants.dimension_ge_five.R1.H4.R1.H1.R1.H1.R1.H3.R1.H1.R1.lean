import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R1_H1_R1_H1_R1_H3_R1

open CategoryTheory Limits AlgebraicTopology Set Topology

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ (n : ℕ) (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N],
    (n = 0 ∨ IsEmpty N) →
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (C : Set X) (_ : Topology.CWComplex C),
      Nonempty (ContinuousMap.HomotopyEquiv N ↥C)

def H2 : Prop :=
  ∀ (n : ℕ) (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N],
    1 ≤ n → Nonempty N →
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (C : Set X) (_ : Topology.CWComplex C),
      Nonempty (ContinuousMap.HomotopyEquiv N ↥C)

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2
  intro n N _ _ _ _
  by_cases hn : n = 0
  · exact h1 n N (Or.inl hn)
  · by_cases hne : Nonempty N
    · exact h2 n N (Nat.one_le_iff_ne_zero.mpr hn) hne
    · exact h1 n N (Or.inr (not_nonempty_iff.mp hne))

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1

import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H1_R1_H4_R1

open CategoryTheory Limits AlgebraicTopology Set Topology

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (p : M) (k : ℕ), 0 < k → k + 2 ≤ n →
    3 ≤ n ∧ (({p} : Set M)ᶜ).Infinite

def H2 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (p : M) (k : ℕ),
    3 ≤ n → 0 < k → k + 2 ≤ n → (({p} : Set M)ᶜ).Infinite →
    Nonempty (((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).obj
        (TopCat.of ↥(({p} : Set M)ᶜ)) ≅
      ((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of M))

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
  intro h1 h2
  intro n M _ _ _ p k hk hkn
  rcases h1 n M p k hk hkn with ⟨hn3, hinf⟩
  exact h2 n M p k hn3 hk hkn hinf

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1

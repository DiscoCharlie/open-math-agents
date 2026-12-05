import OMAReductions.R_Erdos86_erdos_86_R1_H2_R1

namespace OMA.R_Erdos86_erdos_86_R1_H2_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  (∀ r : ℕ, ∃ m : ℕ,
    ∀ L R : SimpleGraph (Fin m → Bool), L ≤ hypercube m → R ≤ hypercube m →
      ¬ cycleGraph 4 ⊑ L → ¬ cycleGraph 4 ⊑ R →
      (∀ J : SimpleGraph (Fin m → Bool), L ≤ J → J ≤ hypercube m → ¬ cycleGraph 4 ⊑ J → J = L) →
      (∀ J : SimpleGraph (Fin m → Bool), R ≤ J → J ≤ hypercube m → ¬ cycleGraph 4 ⊑ J → J = R) →
      ∃ M : Finset ((Fin m → Bool) × (Fin m → Bool)),
        (∀ e ∈ M, L.Adj e.1 e.2 ∧ R.Adj e.1 e.2) ∧
        (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint ({e.1, e.2} : Set (Fin m → Bool)) ({f.1, f.2} : Set (Fin m → Bool))) ∧
        2 ^ (r + 1) * (L.edgeSet.ncard + R.edgeSet.ncard + 2 ^ m) ≤
          (2 ^ r + 1) * (m + 1) * 2 ^ m + 2 ^ (r + 1) * M.card) →
  ∀ δ : ℝ, 0 < δ → ∃ m : ℕ,
    ∀ L R : SimpleGraph (Fin m → Bool), L ≤ hypercube m → R ≤ hypercube m →
      ¬ cycleGraph 4 ⊑ L → ¬ cycleGraph 4 ⊑ R →
      (∀ J : SimpleGraph (Fin m → Bool), L ≤ J → J ≤ hypercube m → ¬ cycleGraph 4 ⊑ J → J = L) →
      (∀ J : SimpleGraph (Fin m → Bool), R ≤ J → J ≤ hypercube m → ¬ cycleGraph 4 ⊑ J → J = R) →
      ∃ M : Finset ((Fin m → Bool) × (Fin m → Bool)),
        (∀ e ∈ M, L.Adj e.1 e.2 ∧ R.Adj e.1 e.2) ∧
        (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint ({e.1, e.2} : Set (Fin m → Bool)) ({f.1, f.2} : Set (Fin m → Bool))) ∧
        (L.edgeSet.ncard : ℝ) + R.edgeSet.ncard + 2 ^ m ≤
          (1 / 2 + δ) * ((m : ℝ) + 1) * 2 ^ m + M.card

def H2 : Prop :=
  ∀ r : ℕ, ∃ m : ℕ,
    ∀ L R : SimpleGraph (Fin m → Bool), L ≤ hypercube m → R ≤ hypercube m →
      ¬ cycleGraph 4 ⊑ L → ¬ cycleGraph 4 ⊑ R →
      (∀ J : SimpleGraph (Fin m → Bool), L ≤ J → J ≤ hypercube m → ¬ cycleGraph 4 ⊑ J → J = L) →
      (∀ J : SimpleGraph (Fin m → Bool), R ≤ J → J ≤ hypercube m → ¬ cycleGraph 4 ⊑ J → J = R) →
      ∃ M : Finset ((Fin m → Bool) × (Fin m → Bool)),
        (∀ e ∈ M, L.Adj e.1 e.2 ∧ R.Adj e.1 e.2) ∧
        (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint ({e.1, e.2} : Set (Fin m → Bool)) ({f.1, f.2} : Set (Fin m → Bool))) ∧
        2 ^ (r + 1) * (L.edgeSet.ncard + R.edgeSet.ncard + 2 ^ m) ≤
          (2 ^ r + 1) * (m + 1) * 2 ^ m + 2 ^ (r + 1) * M.card

theorem main : H1 → H2 → OMA.R_Erdos86_erdos_86_R1_H2_R1.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos86_erdos_86_R1_H2_R1_H2_R1

import OMAReductions.R_Erdos78_erdos_78_variants_strongly_explicit_R2

namespace OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R2_H2_R1

open ComplexityTheory Erdos78

def H1 : Prop :=
  (∃ C : ℕ, 1 ≤ C ∧ ∃ adj : ℕ × ℕ × ℕ → Bool, IsPolyTime adj ∧ ∃ N : ℕ, ∀ n ≥ N,
    Erdos78.NoHomogeneousSet (Erdos78.stronglyExplicitGraph adj n) ((Nat.log 2 n + C - 1) / C)) →
  ∃ C : ℕ, 1 ≤ C ∧ ∃ adj : ℕ × ℕ × ℕ → Bool, IsPolyTime adj ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
    Nat.log 2 n ≤ C * m → Erdos78.NoHomogeneousSet (Erdos78.stronglyExplicitGraph adj n) m

def H2 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∃ adj : ℕ × ℕ × ℕ → Bool, IsPolyTime adj ∧ ∃ N : ℕ, ∀ n ≥ N,
    Erdos78.NoHomogeneousSet (Erdos78.stronglyExplicitGraph adj n) ((Nat.log 2 n + C - 1) / C)

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R2.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R2_H2_R1

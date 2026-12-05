import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R2

/-!
# Erdős Problem 78 (strongly explicit Li form): binary-logarithm explicit-threshold core

The parent subgoal asks for `C > 0` and a polynomial-time strongly explicit graph family with no
homogeneous set of size `(Nat.log 3 n) ^ C` eventually (`atTop`).

Using `Nat.log 2 n / 2 ≤ Nat.log 3 n` for `n ≥ 1` and upward monotonicity of `NoHomogeneousSet`, we
reduce to binary logarithms `(Nat.log 2 n / 2) ^ (C + 1)` with an explicit threshold `N` and
unconstrained `C : ℕ`.
-/

namespace OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R2_H2_R1

open Filter ComplexityTheory

/-- Bridge: binary-logarithm explicit-threshold witnesses imply the parent base-3 `atTop` core. -/
def H1 : Prop :=
  (∃ C : ℕ, ∃ adj : ℕ × ℕ × ℕ → Bool, IsPolyTime adj ∧
      ∃ N : ℕ, ∀ n ≥ N,
        Erdos78.NoHomogeneousSet (Erdos78.stronglyExplicitGraph adj n)
          ((Nat.log 2 n / 2) ^ (C + 1))) →
    ∃ C : ℕ, 0 < C ∧ ∃ adj : ℕ × ℕ × ℕ → Bool, IsPolyTime adj ∧
      ∀ᶠ n in atTop,
        Erdos78.NoHomogeneousSet (Erdos78.stronglyExplicitGraph adj n) (Nat.log 3 n ^ C)

/-- Binary-logarithm core: explicit threshold `N` and exponent `C + 1` with base-2 log. -/
def H2 : Prop :=
  ∃ C : ℕ, ∃ adj : ℕ × ℕ × ℕ → Bool, IsPolyTime adj ∧
    ∃ N : ℕ, ∀ n ≥ N,
      Erdos78.NoHomogeneousSet (Erdos78.stronglyExplicitGraph adj n)
        ((Nat.log 2 n / 2) ^ (C + 1))

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R2.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R2_H2_R1

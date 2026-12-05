import OMAReductions.R_Erdos78_erdos_78_variants_cohen_R3

/-!
# Erdős Problem 78 (Cohen form): iterated binary-logarithm explicit-threshold core

The parent subgoal asks for `C > 0` and a polynomial-time weakly explicit graph family with no
homogeneous set of size `2 ^ (Nat.log 3 (Nat.log 3 n) ^ C)` eventually (`atTop`).

For `n ≥ 4`, letting `k = (Nat.log 2 (Nat.log 2 n) - 1) / 2`, we have `2 * k + 1 ≤ Nat.log 2 (Nat.log 2 n)`,
so `2 * 3 ^ k ≤ 2 ^ (2 * k + 1) ≤ Nat.log 2 n`, hence `3 ^ k ≤ Nat.log 2 n / 2 ≤ Nat.log 3 n`, and
therefore `k ≤ Nat.log 3 (Nat.log 3 n)`. By upward monotonicity of `NoHomogeneousSet`, we reduce to
iterated base-2 logarithms with an explicit threshold `N` and exponent `C + 1`.
-/

namespace OMA.R_Erdos78_erdos_78_variants_cohen_R3_H2_R1

open Filter ComplexityTheory

/-- Bridge: iterated binary-logarithm witnesses imply the parent iterated base-3 `atTop` core. -/
def H1 : Prop :=
  (∃ C : ℕ, ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTime adj ∧
      ∃ N : ℕ, ∀ n ≥ N,
        Erdos78.NoHomogeneousSet (Erdos78.explicitGraph adj n)
          (2 ^ (((Nat.log 2 (Nat.log 2 n) - 1) / 2) ^ (C + 1)))) →
    ∃ C : ℕ, 0 < C ∧ ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTime adj ∧
      ∀ᶠ n in atTop,
        Erdos78.NoHomogeneousSet (Erdos78.explicitGraph adj n) (2 ^ (Nat.log 3 (Nat.log 3 n) ^ C))

/-- Iterated binary-logarithm core: explicit threshold `N` and exponent `C + 1`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTime adj ∧
    ∃ N : ℕ, ∀ n ≥ N,
      Erdos78.NoHomogeneousSet (Erdos78.explicitGraph adj n)
        (2 ^ (((Nat.log 2 (Nat.log 2 n) - 1) / 2) ^ (C + 1)))

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_cohen_R3.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos78_erdos_78_variants_cohen_R3_H2_R1

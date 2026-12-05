import OMAReductions.R_Erdos30_erdos_30_R4

/-!
# Erdős Problem 30 (`R4.H2`): pure-`ℕ` dyadic short-interval prime-power core

The parent subgoal asks that for every `0 < δ < 21 / 40`, eventually
`Chebyshev.psi (n - n ^ δ) < Chebyshev.psi n`.

We eliminate `Chebyshev.psi`, `Real.rpow`, `Filter.Eventually`, and real `δ` completely:
if `q ≤ n` is a prime power (`IsPrimePow q`) with `(n - q) ^ (2 ^ (m + 1)) < n`, then
`(n : ℝ) - (n : ℝ) ^ (1 / 2 ^ (m + 1)) < q ≤ n`, so `q` contributes a strictly positive
`vonMangoldt q > 0` term to `Chebyshev.psi n` outside `Ioc 0 ⌊n - n ^ δ⌋₊`.
-/

namespace OMA.R_Erdos30_erdos_30_R4_H2_R1

/-- Bridge: pure-`ℕ` dyadic short-interval prime powers imply the parent `Chebyshev.psi` core. -/
def H1 : Prop :=
  (∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ∃ q : ℕ, IsPrimePow q ∧ q ≤ n ∧ (n - q) ^ (2 ^ (m + 1)) < n) →
    ∀ δ : ℝ, 0 < δ → δ < (21 : ℝ) / 40 → ∀ᶠ n : ℕ in Filter.atTop,
      Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ δ) < Chebyshev.psi (n : ℝ)

/-- Pure-`ℕ` dyadic prime-power core: for every `m`, eventually every `n` has a prime power `q ≤ n`
with `(n - q) ^ (2 ^ (m + 1)) < n`. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    ∃ q : ℕ, IsPrimePow q ∧ q ≤ n ∧ (n - q) ^ (2 ^ (m + 1)) < n

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R4.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos30_erdos_30_R4_H2_R1

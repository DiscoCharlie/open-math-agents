import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R2

open Filter Finset Real
open scoped BigOperators

namespace OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1

def H1 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, (1 : ℝ) / (2 : ℝ) ^ k ≤ ε) ∧
  0 < Real.log 2

def H2 : Prop :=
  let mass (X : ℕ) := ∑ p ∈ (Icc 32 X).filter (fun p =>
    p.Prime ∧ (∀ q ∈ (p + 2).primeFactorsList, p < q ^ 10) ∧
    (p + 2).primeFactorsList.length = 3 ∧
    ((p + 2).primeFactorsList.filter (fun q => decide (q ^ 5 ≤ p ^ 2))).length = 1),
    (log (p : ℝ) / (p : ℝ)) * (1 / 2 : ℝ)
  let boundary (n : ℕ) := (2 : ℕ) ^ (2 ^ n)
  let I := ∫ s in (1 / 10 : ℝ)..(1 / 5 : ℝ), log ((3 - 5 * s) / 2) / (s * (1 - s))
  let K := (4 * (6603 / 10000 : ℝ) / (541 / 1000) + 1 / 1000) / 2
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
    mass (boundary (n + 1)) - mass (boundary n) ≤ (K * I + (1 : ℝ) / (2 : ℝ) ^ k) * log 2

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H2_R2.H1 := by
  intro h1 h2
  rcases h1 with ⟨hdyad, hlog2⟩
  dsimp only [H2, OMA.R_TwinPrimes_twin_primes_R2_H2_R2.H1] at h2 ⊢
  intro ε hε
  rcases hdyad ε hε with ⟨k, hk⟩
  filter_upwards [h2 k] with n hn
  exact le_trans hn (mul_le_mul_of_nonneg_right (by linarith) hlog2.le)

end OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1

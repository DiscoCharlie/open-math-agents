import OMAReductions.R_TwinPrimes_twin_primes_R1_H2_R1

open Filter Finset Real
open scoped Topology BigOperators ArithmeticFunction.Moebius

namespace OMA.R_TwinPrimes_twin_primes_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℝ, 0 < r → ∀ M N : ℕ, M ≤ N → 2 ≤ N →
    max M 2 ≤ N ∧ 0 < log (N : ℝ) ∧ 0 < log ((N : ℝ) ^ r)

def H2 : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧ ∃ l k : ℕ, 0 < l ∧
    let R (N : ℕ) : ℝ := (N : ℝ) ^ r
    let w (N n : ℕ) : ℝ :=
      ((∑ d ∈ (Icc 1 ⌊R N⌋₊).filter (fun d => d ∣ n * (n + 2)),
          (μ d : ℝ) * (log (R N / d)) ^ (2 + l)) / (Nat.factorial (2 + l) : ℝ)) ^ 2
    let C (N : ℕ) : ℝ := (N : ℝ) * (log (R N)) ^ (2 + 2 * l) *
      (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ)
    let S2 : ℝ := ∏' p : Nat.Primes,
      (1 - (if (p : ℕ) = 2 then (1 : ℝ) else 2) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2
    ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ 2 ≤ N ∧ 0 < log (N : ℝ) ∧ 0 < log (R N) ∧
      (S2 + 1 / ((k : ℝ) + 1)) * C N * log (N : ℝ) ≤
        ∑ n ∈ (Ioc N (2 * N)).filter (fun n => n % 2 = 1),
          ((if n.Prime then log (n : ℝ) else 0) +
           (if (n + 2).Prime then log ((n + 2 : ℕ) : ℝ) else 0)) * w N n

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R1_H2_R1.H2 := by
  intro h1 h2
  rcases h2 with ⟨r, hr0, hr1, l, k, hl, hbody⟩
  refine ⟨r, hr0, hr1, l, k, hl, ?_⟩
  dsimp only at hbody ⊢
  intro M
  rcases hbody M with ⟨N, hMN, h2N, _, _, hineq⟩
  exact ⟨N, (h1 r hr0 M N hMN h2N).1, hineq⟩

end OMA.R_TwinPrimes_twin_primes_R1_H2_R1_H2_R1

import OMAReductions.R_TwinPrimes_twin_primes_R2_H3_R1

namespace OMA.R_TwinPrimes_twin_primes_R2_H3_R1_H2_R1

def H1 : Prop :=
  (∀ k : ℕ, 0 < 2 ^ k) ∧
  (∀ X : ℕ, 59049 ≤ X → 0 < Real.log (Real.log (X : ℝ)))

def H2 : Prop :=
  ∃ k : ℕ, ∀ N : ℕ, ∃ X : ℕ, max N 59049 ≤ X ∧ 0 < Real.log (Real.log (X : ℝ)) ∧
    let S := (Finset.Icc 32 X).filter (fun p => p.Prime ∧ ∀ q ∈ (p + 2).primeFactorsList, p < q ^ 10)
    (∑ p ∈ S, (Real.log (p : ℝ) / (p : ℝ)) *
      (((2 - (((p + 2).primeFactorsList.filter (fun q => decide (q ^ 5 ≤ p ^ 2))).length : ℝ)) / 4) *
        ((ArithmeticFunction.liouville (p + 2) : ℤ) : ℝ))) ≤
      (2 / 5 - 1 / ((2 ^ k : ℕ) : ℝ)) * Real.log (Real.log (X : ℝ))

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H3_R1.H2 := by
  intro h1 h2
  rcases h1 with ⟨hpow, _hlog⟩
  rcases h2 with ⟨k, hbody⟩
  refine ⟨2 ^ k, hpow k, fun N => ?_⟩
  rcases hbody N with ⟨X, hX, _, hineq⟩
  exact ⟨X, le_trans (le_max_left N 59049) hX, hineq⟩

end OMA.R_TwinPrimes_twin_primes_R2_H3_R1_H2_R1

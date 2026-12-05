import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R1

namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R1_H2_R1

def H1 : Prop :=
  (∀ X : ℕ, 59049 ≤ X → 0 < Real.log (Real.log (X : ℝ))) ∧
  (∀ a b : ℕ, 1 ≤ b → 13 * b < 10 * a → (13 / 10 : ℝ) < (a : ℝ) / (b : ℝ))

def H2 : Prop :=
  ∃ a b : ℕ, 1 ≤ b ∧ 13 * b < 10 * a ∧
    ∀ᶠ X : ℕ in Filter.atTop, 59049 ≤ X → 0 < Real.log (Real.log (X : ℝ)) →
      ((a : ℝ) / (b : ℝ)) * Real.log (Real.log (X : ℝ)) ≤
        ∑ p ∈ (Finset.Icc 59049 X).filter
            (fun p => p.Prime ∧ p % 6 = 5 ∧ ∀ q ∈ (p + 2).primeFactors, p < q ^ 10),
          (Real.log (p : ℝ) / (p : ℝ)) *
            (1 - (1 / 2 : ℝ) *
              ((∑ q ∈ (p + 2).primeFactors.filter (fun q => q ^ 5 ≤ p ^ 2),
                (p + 2).factorization q : ℕ) : ℝ))

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R1.H2 := by
  intro h1 h2
  rcases h1 with ⟨hloglog, hrat⟩
  rcases h2 with ⟨a, b, hb, hab, hev⟩
  refine ⟨(a : ℝ) / (b : ℝ), hrat a b hb hab, ?_⟩
  filter_upwards [hev, Filter.eventually_ge_atTop 59049] with X hX hX59
  exact hX hX59 (hloglog X hX59)

end OMA.R_TwinPrimes_twin_primes_R2_H1_R1_H2_R1

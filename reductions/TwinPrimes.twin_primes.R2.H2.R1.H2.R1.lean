import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R1

namespace OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H2_R1

def H1 : Prop :=
  (∀ X : ℕ, 59049 ≤ X → 0 < Real.log (Real.log (X : ℝ))) ∧
  (∀ a b : ℕ, 1 ≤ b → 2 * a < b → (a : ℝ) / (b : ℝ) < 1 / 2)

def H2 : Prop :=
  ∃ a b : ℕ, 1 ≤ b ∧ 2 * a < b ∧
    ∀ᶠ X : ℕ in Filter.atTop, 59049 ≤ X → 0 < Real.log (Real.log (X : ℝ)) →
      let T : Finset ℕ := (Finset.Icc 59049 X).filter (fun p =>
        p.Prime ∧ p % 6 = 5 ∧
        ∃ q₁ ∈ Finset.Icc 5 (p + 2), ∃ q₂ ∈ Finset.Icc (q₁ + 1) (p + 2),
          ∃ q₃ ∈ Finset.Icc q₂ (p + 2),
            q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ p + 2 = q₁ * q₂ * q₃ ∧
            p < q₁ ^ 10 ∧ q₁ ^ 5 ≤ p ^ 2 ∧ p ^ 2 < q₂ ^ 5)
      (∑ p ∈ T, Real.log (p : ℝ) / (p : ℝ)) ≤ ((a : ℝ) / (b : ℝ)) * Real.log (Real.log (X : ℝ))

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H2_R1.H2 := by
  intro h1 h2
  rcases h1 with ⟨hloglog, hrat⟩
  rcases h2 with ⟨a, b, hb, hab, hev⟩
  refine ⟨(a : ℝ) / (b : ℝ), hrat a b hb hab, ?_⟩
  filter_upwards [hev, Filter.eventually_ge_atTop 59049] with X hX hX59
  exact hX hX59 (hloglog X hX59)

end OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H2_R1

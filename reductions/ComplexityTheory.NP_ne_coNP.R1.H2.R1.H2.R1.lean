import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1
import Mathlib

/-!
# Monomial Domination Elimination of `Polynomial ℕ` (`NP_ne_coNP.R1.H2.R1.H2.R1`)

We deepen `OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1.H2` (Krajíček–Pudlák's hard polynomial-time
tautology-generator conjecture) by eliminating universal quantification over arbitrary polynomials
`q : Polynomial ℕ` in favor of pure integer powers `(u.length + 2) ^ d`:

1. **Uniform Monomial Domination (`H1`)**: every polynomial `q : Polynomial ℕ` is dominated
   pointwise on `ℕ` by `(n + 2) ^ d` for a single explicit exponent
   `d = q.natDegree + ∑ i ∈ q.support, q.coeff i`.
2. **Polynomial-Free Krajíček–Pudlák Core (`H2`)**: replaces `∀ q : Polynomial ℕ, ... q.eval u.length < v.length`
   with the pure natural-number super-polynomial lower bound
   `∀ d : ℕ, ∃ u, ∀ v, F v = E u → (u.length + 2) ^ d < v.length`.
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1_H2_R1

open ComplexityTheory

/-- Every polynomial over `ℕ` is pointwise dominated by `(n + 2) ^ d` for some `d : ℕ`. -/
def H1 : Prop :=
  ∀ q : Polynomial ℕ, ∃ d : ℕ, ∀ n : ℕ, q.eval n ≤ (n + 2) ^ d

/-- Polynomial-free Krajíček–Pudlák hard generator core: super-polynomial proof lengths
exceeding `(u.length + 2) ^ d` for every `d : ℕ`. -/
def H2 : Prop :=
  ∃ L : DecisionProblem, L ∈ coNP ∧ (∃ a, L a = true) ∧
    ∀ F : List Bool → List Bool,
      IsPolyTime F → (∀ x, L x = true ↔ ∃ v, F v = x) →
      ∃ E : List Bool → List Bool, IsPolyTime E ∧ (∀ u, L (E u) = true) ∧
        ∀ d : ℕ, ∃ u, ∀ v, F v = E u → (u.length + 2) ^ d < v.length

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1.H2 := by
  rintro hdom ⟨L, hcoNP, ha, hgen⟩
  refine ⟨L, hcoNP, ha, fun F hF hsys => ?_⟩
  obtain ⟨E, hE, hEL, hpow⟩ := hgen F hF hsys
  refine ⟨E, hE, hEL, fun q => ?_⟩
  obtain ⟨d, hd⟩ := hdom q
  obtain ⟨u, hu⟩ := hpow d
  exact ⟨u, fun v hv => lt_of_le_of_lt (hd u.length) (hu v hv)⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1_H2_R1

import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1

open ComplexityTheory BitstringEncoding Turing

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (L : DecisionProblem), (∀ x, L x = true) →
    ∃ F₀ : List Bool → List Bool, IsPolyTime F₀ ∧ ∀ x, L x = true ↔ ∃ v, F₀ v = x

def H2 : Prop :=
  ∀ (L : DecisionProblem) (a b : List Bool),
    L ∈ coNP → L a = true → L b = false →
    ∃ F₀ : List Bool → List Bool, IsPolyTime F₀ ∧ ∀ x, L x = true ↔ ∃ v, F₀ v = x

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1.H1 := by
  intro h1 h2 L a hL ha
  by_cases hall : ∀ x, L x = true
  · exact h1 L hall
  · push_neg at hall
    rcases hall with ⟨b, hb⟩
    have hbf : L b = false := Bool.eq_false_iff.mpr hb
    exact h2 L a b hL ha hbf

end OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1_H1_R1

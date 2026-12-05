import OMAReductions.R_Erdos92_erdos_92_variants_weak_R1_H1_R1

open Filter MeasureTheory NumberField
open scoped BigOperators EuclideanGeometry

namespace OMA.R_Erdos92_erdos_92_variants_weak_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (F K : Type) [Field F] [CharZero F] [NumberField F]
    [Field K] [CharZero K] [NumberField K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K],
    Module.finrank ℚ K = 2 * Module.finrank ℚ F ∧
    Even (Module.finrank ℚ K) ∧
    2 ≤ Module.finrank ℚ K

def H2 : Prop :=
  ∀ (F K : Type) [Field F] [CharZero F] [NumberField F] [IsTotallyReal F]
    [Field K] [CharZero K] [NumberField K] [IsTotallyComplex K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K]
    (S_Q : Finset ℕ) (e f k : ℕ → ℕ) (lam : ℝ),
    1 ≤ Module.finrank ℚ F →
    Module.finrank ℚ K = 2 * Module.finrank ℚ F →
    Even (Module.finrank ℚ K) →
    2 ≤ Module.finrank ℚ K →
    1 < lam →
    |(NumberField.discr K : ℝ)| / |(NumberField.discr F : ℝ)| ≤ lam ^ (Module.finrank ℚ F) →
    (∀ p ∈ S_Q, p.Prime ∧ 1 ≤ e p ∧ 1 ≤ f p ∧ 1 ≤ k p) →
    (∀ p ∈ S_Q, ∀ 𝔭 ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
      𝔭.ramificationIdx ℤ = e p ∧ 𝔭.inertiaDeg ℤ ≤ f p ∧ Nat.card (𝔭.primesOver (𝓞 K)) = 2) →
    ∃ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * Module.finrank ℚ F))))
      (ρ : ℝ) (π : Λ →+ EuclideanSpace ℝ (Fin 2)) (S : Finset Λ),
      0 < ρ ∧
      (∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * Module.finrank ℚ F)))‖) ∧
      Function.Injective π ∧
      (∀ v ∈ S, ‖(v : EuclideanSpace ℝ (Fin (2 * Module.finrank ℚ F)))‖ ≤ 1) ∧
      (∀ v ∈ S, ‖π v‖ = 1) ∧
      ρ⁻¹ ≤ ∏ p ∈ S_Q, (p : ℝ) ^ ((k p : ℝ) / (2 * (e p : ℝ))) ∧
      ∏ p ∈ S_Q, ((k p : ℝ) + 1) ^ ((Module.finrank ℚ F : ℝ) / ((e p : ℝ) * (f p : ℝ))) ≤
        (S.card : ℝ) * (2 ^ (Module.finrank ℚ F) *
          (8 * lam ^ 2 * (Real.sqrt lam * Real.log lam * (Real.exp 1 / (4 * Real.pi))) ^
            (Module.finrank ℚ F)))

theorem main : H1 → H2 → OMA.R_Erdos92_erdos_92_variants_weak_R1_H1_R1.H2 := by
  intro h1 h2
  intro F K _ _ _ _ _ _ _ _ _ _ S_Q e f k lam hF hlam hdiscr hp1 hp2
  rcases h1 F K with ⟨hdeg, hev, hge2⟩
  exact h2 F K S_Q e f k lam hF hdeg hev hge2 hlam hdiscr hp1 hp2

end OMA.R_Erdos92_erdos_92_variants_weak_R1_H1_R1_H2_R1

import OMAReductions.R_Erdos92_erdos_92_variants_weak_R1_H1_R1

open Filter MeasureTheory NumberField
open scoped BigOperators EuclideanGeometry

namespace OMA.R_Erdos92_erdos_92_variants_weak_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ N : ℕ, ∃ m : ℕ, N ≤ 2 ^ m

def H2 : Prop :=
  ∃ (S_Q : Finset ℕ) (e f k : ℕ → ℕ) (lam R : ℝ),
    1 < lam ∧ 1 < R ∧
    (∀ p ∈ S_Q, p.Prime ∧ 1 ≤ e p ∧ 1 ≤ f p ∧ 1 ≤ k p) ∧
    lam ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log lam) <
      (1 - 1 / R) * Real.sqrt (2 * Real.pi / Real.exp 1) *
        (∏ p ∈ S_Q, ((k p : ℝ) + 1) ^ ((1 : ℝ) / (2 * (e p : ℝ) * (f p : ℝ)))) ∧
    ∀ m : ℕ, ∃ (F K : Type) (_ : Field F) (_ : CharZero F) (_ : NumberField F)
      (_ : IsTotallyReal F) (_ : Field K) (_ : CharZero K) (_ : NumberField K)
      (_ : IsTotallyComplex K) (_ : Algebra F K) (_ : Algebra.IsQuadraticExtension F K),
      2 ^ m ≤ Module.finrank ℚ F ∧
      |(NumberField.discr K : ℝ)| / |(NumberField.discr F : ℝ)| ≤ lam ^ (Module.finrank ℚ F) ∧
      ∀ p ∈ S_Q, ∀ 𝔭 ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
        𝔭.ramificationIdx ℤ = e p ∧ 𝔭.inertiaDeg ℤ ≤ f p ∧ Nat.card (𝔭.primesOver (𝓞 K)) = 2

theorem main : H1 → H2 → OMA.R_Erdos92_erdos_92_variants_weak_R1_H1_R1.H1 := by
  intro h1 h2
  rcases h2 with ⟨S_Q, e, f, k, lam, R, hlam, hR, hp, hpack, hbody⟩
  refine ⟨S_Q, e, f, k, lam, R, hlam, hR, hp, hpack, fun N => ?_⟩
  rcases h1 N with ⟨m, hm⟩
  rcases hbody m with ⟨F, K, h1F, h2F, h3F, h4F, h1K, h2K, h3K, h4K, hA, hQ, hdeg, hdiscr, hsplit⟩
  exact ⟨F, K, h1F, h2F, h3F, h4F, h1K, h2K, h3K, h4K, hA, hQ, le_trans hm hdeg, hdiscr, hsplit⟩

end OMA.R_Erdos92_erdos_92_variants_weak_R1_H1_R1_H1_R1

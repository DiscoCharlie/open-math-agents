import OMAReductions.R_Erdos92_erdos_92_variants_weak_R2

open NumberField

namespace OMA.R_Erdos92_erdos_92_variants_weak_R2_H1_R1

def H1 : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ 2 ^ k

def H2 : Prop :=
  let S : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,47,71,79,97,101,107,109,139,151,163,167,179}
  let e (p : ℕ) : ℕ := if p ≤ 29 then 2 else 1
  ∀ k : ℕ, ∃ (F K : Type) (_ : Field F) (_ : CharZero F) (_ : NumberField F)
      (_ : IsTotallyReal F) (_ : Field K) (_ : CharZero K) (_ : NumberField K)
      (_ : IsTotallyComplex K) (_ : Algebra F K) (_ : Algebra.IsQuadraticExtension F K),
    2 ^ k ≤ Module.finrank ℚ F ∧
    |(NumberField.discr K : ℝ)| / |(NumberField.discr F : ℝ)| ≤
      (Real.sqrt 26165522663340060) ^ (Module.finrank ℚ F) ∧
    ∀ p ∈ S, ∀ 𝔭 ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
      𝔭.ramificationIdx ℤ = e p ∧ 𝔭.inertiaDeg ℤ ≤ 2 ∧ Nat.card (𝔭.primesOver (𝓞 K)) = 2

theorem main : H1 → H2 → OMA.R_Erdos92_erdos_92_variants_weak_R2.H1 := by
  intro h1 h2
  dsimp only [H2, OMA.R_Erdos92_erdos_92_variants_weak_R2.H1] at h2 ⊢
  intro N
  rcases h1 N with ⟨k, hk⟩
  rcases h2 k with ⟨F, K, h1F, h2F, h3F, h4F, h1K, h2K, h3K, h4K, hA, hQ, hdeg, hdiscr, hsplit⟩
  exact ⟨F, K, h1F, h2F, h3F, h4F, h1K, h2K, h3K, h4K, hA, hQ, le_trans hk hdeg, hdiscr, hsplit⟩

end OMA.R_Erdos92_erdos_92_variants_weak_R2_H1_R1

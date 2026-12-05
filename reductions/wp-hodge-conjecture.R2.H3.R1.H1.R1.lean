import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators

namespace OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1

def H1 : Prop :=
  ∀ k d n : ℕ, 2 ≤ k → k + 2 ≤ d → k + 2 ≤ n →
    (k = 2 ∧ 4 ≤ d ∧ 4 ≤ n) ∨ (3 ≤ k ∧ 5 ≤ d ∧ 5 ≤ n ∧ k + 2 ≤ d ∧ k + 2 ≤ n)

def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  4 ≤ d → 4 ≤ n →
  ∀ c : Chain 4 (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) 4, OffDiagonalTest X d 2 ω → period ω c = 0) →
  (¬ ∃ (Y₀ : Set (HSpace n)), Y₀ ⊆ X ∧ ProjAlg n Y₀ ∧
    ∃ (e : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ), f.IsHomogeneous e ∧
      (∃ L' : Fin 4 → Fin (n + 1) → ℂ,
        ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ Y₀ →
          MvPolynomial.eval z f ≠ 0 ∨ ∃ q : Fin 4, (∑ i : Fin (n + 1), L' q i * z i) ≠ 0) ∧
      ∃ a : Chain 4 (HSpace n),
        ChainIn (Y₀ ∩ {x : HSpace n | ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = x ∧
          MvPolynomial.eval w f = 0}) a ∧ IsCycle a ∧
        ∃ b : Chain 5 (HSpace n), ChainIn X b ∧ boundary 4 b = c - a) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n 4 Y ∧
    ∃ a : Chain 4 (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain 5 (HSpace n), ChainIn X b ∧ boundary 4 b = c - a) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n 3 Y ∧
    ∃ a : Chain 4 (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain 5 (HSpace n), ChainIn X b ∧ boundary 4 b = c - a

def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 3 ≤ k → 5 ≤ d → 5 ≤ n → k + 2 ≤ d → k + 2 ≤ n →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  (¬ ∃ (Y₀ : Set (HSpace n)), Y₀ ⊆ X ∧ ProjAlg n Y₀ ∧
    ∃ (e : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ), f.IsHomogeneous e ∧
      (∃ L' : Fin (k + 2) → Fin (n + 1) → ℂ,
        ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ Y₀ →
          MvPolynomial.eval z f ≠ 0 ∨ ∃ q : Fin (k + 2), (∑ i : Fin (n + 1), L' q i * z i) ≠ 0) ∧
      ∃ a : Chain (2 * k) (HSpace n),
        ChainIn (Y₀ ∩ {x : HSpace n | ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = x ∧
          MvPolynomial.eval w f = 0}) a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (k + 2) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (k + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2_H3_R1.H1 := by
  intro h1 h2 h3
  intro n d X hX k hk hkd hkn c hc hsm hcyc hoff hnh hsup
  rcases h1 k d n hk hkd hkn with ⟨rfl, hd4, hn4⟩ | ⟨hk3, hd5, hn5, hkd', hkn'⟩
  · exact h2 n d X hX hd4 hn4 c hc hsm hcyc hoff hnh hsup
  · exact h3 n d X hX k hk3 hd5 hn5 hkd' hkn' c hc hsm hcyc hoff hnh hsup

end OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1

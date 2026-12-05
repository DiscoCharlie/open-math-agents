import OMAReductions.R_wp_hodge_conjecture_R1

open OMA.S_wp_hodge_conjecture MeasureTheory
open scoped BigOperators

namespace OMA.R_wp_hodge_conjecture_R1_H1_R1

def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → d = 2 ∨ 3 ≤ d

def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (HSpace n)), SmoothProj n 2 X →
  ∀ c : Chain 2 (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) 2, OffDiagonalTest X 2 1 ω → period ω c = 0) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n 1 Y ∧
    ∃ a : Chain 2 (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain 3 (HSpace n), ChainIn X b ∧ boundary 2 b = c - a

def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 3 ≤ d →
  ∀ c : Chain (2 * (d - 1)) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * (d - 1)), OffDiagonalTest X d (d - 1) ω → period ω c = 0) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (d - 1) Y ∧
    ∃ a : Chain (2 * (d - 1)) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * (d - 1) + 1) (HSpace n), ChainIn X b ∧ boundary (2 * (d - 1)) b = c - a

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R1.H1 := by
  intro h1 h2 h3
  intro n d X hX hd c hc hsm hcyc hoff
  rcases h1 d hd with rfl | hd3
  · exact h2 n X hX c hc hsm hcyc hoff
  · exact h3 n d X hX hd3 c hc hsm hcyc hoff

end OMA.R_wp_hodge_conjecture_R1_H1_R1

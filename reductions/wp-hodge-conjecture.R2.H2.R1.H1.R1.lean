import OMAReductions.R_wp_hodge_conjecture_R2_H2_R1

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators

namespace OMA.R_wp_hodge_conjecture_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → d = 3 ∨ 4 ≤ d

def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (HSpace n)), SmoothProj n 3 X →
  3 ≤ n →
  ∀ c : Chain 2 (HSpace n), ChainIn X c → IsCycle c →
  (¬ ∃ S : Finset (HSpace n), (S : Set (HSpace n)) ⊆ X ∧ ChainIn (S : Set (HSpace n)) c) →
  (¬ ∃ W : Submodule ℂ (Fin (n + 1) → ℂ), Module.finrank ℂ W ≤ 3 ∧
    ∃ a : Chain 2 (HSpace n),
      ChainIn (X ∩ {x : HSpace n | ∃ w ∈ W, w ≠ 0 ∧ projPt w = x}) a ∧ IsCycle a ∧
      ∃ b : Chain 3 (HSpace n), ChainIn X b ∧ boundary 2 b = c - a) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n 2 Y ∧
    ∃ a : Chain 2 (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain 3 (HSpace n), ChainIn X b ∧ boundary 2 b = c - a

def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  4 ≤ d → 3 ≤ n →
  ∀ c : Chain 2 (HSpace n), ChainIn X c → IsCycle c →
  (¬ ∃ S : Finset (HSpace n), (S : Set (HSpace n)) ⊆ X ∧ ChainIn (S : Set (HSpace n)) c) →
  (¬ ∃ W : Submodule ℂ (Fin (n + 1) → ℂ), Module.finrank ℂ W ≤ 3 ∧
    ∃ a : Chain 2 (HSpace n),
      ChainIn (X ∩ {x : HSpace n | ∃ w ∈ W, w ≠ 0 ∧ projPt w = x}) a ∧ IsCycle a ∧
      ∃ b : Chain 3 (HSpace n), ChainIn X b ∧ boundary 2 b = c - a) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n 2 Y ∧
    ∃ a : Chain 2 (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain 3 (HSpace n), ChainIn X b ∧ boundary 2 b = c - a

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2_H2_R1.H1 := by
  intro h1 h2 h3
  intro n d X hX hd hn c hc hcyc hfin hW
  rcases h1 d hd with rfl | hd4
  · exact h2 n X hX hn c hc hcyc hfin hW
  · exact h3 n d X hX hd4 hn c hc hcyc hfin hW

end OMA.R_wp_hodge_conjecture_R2_H2_R1_H1_R1

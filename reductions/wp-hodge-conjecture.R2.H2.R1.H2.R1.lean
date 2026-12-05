import OMAReductions.R_wp_hodge_conjecture_R2_H2_R1

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators

namespace OMA.R_wp_hodge_conjecture_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k d n : ℕ, 2 ≤ k → 2 * k < d → 2 * k < n →
    (k = 2 ∧ 5 ≤ d ∧ 5 ≤ n) ∨ (3 ≤ k ∧ 7 ≤ d ∧ 7 ≤ n ∧ 2 * k < d ∧ 2 * k < n)

def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  5 ≤ d → 5 ≤ n →
  ∀ c : Chain 4 (HSpace n), ChainIn X c → IsCycle c →
  (¬ ∃ S : Finset (HSpace n), (S : Set (HSpace n)) ⊆ X ∧ ChainIn (S : Set (HSpace n)) c) →
  (¬ ∃ W : Submodule ℂ (Fin (n + 1) → ℂ), Module.finrank ℂ W ≤ 5 ∧
    ∃ a : Chain 4 (HSpace n),
      ChainIn (X ∩ {x : HSpace n | ∃ w ∈ W, w ≠ 0 ∧ projPt w = x}) a ∧ IsCycle a ∧
      ∃ b : Chain 5 (HSpace n), ChainIn X b ∧ boundary 4 b = c - a) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n 4 Y ∧
    ∃ a : Chain 4 (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain 5 (HSpace n), ChainIn X b ∧ boundary 4 b = c - a

def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 3 ≤ k → 7 ≤ d → 7 ≤ n → 2 * k < d → 2 * k < n →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsCycle c →
  (¬ ∃ S : Finset (HSpace n), (S : Set (HSpace n)) ⊆ X ∧ ChainIn (S : Set (HSpace n)) c) →
  (¬ ∃ W : Submodule ℂ (Fin (n + 1) → ℂ), Module.finrank ℂ W ≤ 2 * k + 1 ∧
    ∃ a : Chain (2 * k) (HSpace n),
      ChainIn (X ∩ {x : HSpace n | ∃ w ∈ W, w ≠ 0 ∧ projPt w = x}) a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (2 * k) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 h3
  intro n d X hX k hk hkd hkn c hc hcyc hfin hW
  rcases h1 k d n hk hkd hkn with ⟨rfl, hd5, hn5⟩ | ⟨hk3, hd7, hn7, hkd', hkn'⟩
  · exact h2 n d X hX hd5 hn5 c hc hcyc hfin hW
  · exact h3 n d X hX k hk3 hd7 hn7 hkd' hkn' c hc hcyc hfin hW

end OMA.R_wp_hodge_conjecture_R2_H2_R1_H2_R1

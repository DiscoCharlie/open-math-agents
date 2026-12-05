import OMAReductions.R_wp_hodge_conjecture_R2_H1_R1

open OMA.S_wp_hodge_conjecture MeasureTheory Set
open scoped BigOperators

namespace OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k d : ℕ, 1 ≤ k → k + 2 ≤ d → (k = 1 ∧ 3 ≤ d) ∨ (2 ≤ k ∧ 4 ≤ d ∧ k + 2 ≤ d)

def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 3 ≤ d →
  ∀ c : Chain 2 (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) 2, OffDiagonalTest X d 1 ω → period ω c = 0) →
  ¬ (∃ S : Finset (HSpace n), (S : Set (HSpace n)) ⊆ X ∧ ChainIn (S : Set (HSpace n)) c) →
  ¬ (∃ b : Chain 3 (HSpace n), ChainIn X b ∧ boundary 2 b = c) →
  ¬ (∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → (Fin (n + 1) → ℂ)) (h : HSpace n → HChartSpace d)
      (u₀ : HChartSpace d),
      HolLiftInto X U g ∧ u₀ ∈ U ∧ StarConvex ℝ u₀ U ∧
      (fun u => projPt (g u)) '' U = X ∩ V ∧
      ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      ChainIn (X ∩ V) c) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n 2 Y ∧
    ∃ a : Chain 2 (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain 3 (HSpace n), ChainIn X b ∧ boundary 2 b = c - a) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n 1 Y ∧
    ∃ a : Chain 2 (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain 3 (HSpace n), ChainIn X b ∧ boundary 2 b = c - a

def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 2 ≤ k → 4 ≤ d → k + 2 ≤ d →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  ¬ (∃ S : Finset (HSpace n), (S : Set (HSpace n)) ⊆ X ∧ ChainIn (S : Set (HSpace n)) c) →
  ¬ (∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c) →
  ¬ (∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → (Fin (n + 1) → ℂ)) (h : HSpace n → HChartSpace d)
      (u₀ : HChartSpace d),
      HolLiftInto X U g ∧ u₀ ∈ U ∧ StarConvex ℝ u₀ U ∧
      (fun u => projPt (g u)) '' U = X ∩ V ∧
      ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      ChainIn (X ∩ V) c) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (k + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2_H1_R1.H2 := by
  intro h1 h2 h3
  intro n d X hX k hk hkd c hc hsm hcyc hoff hfin hnb hchart hsup
  rcases h1 k d hk hkd with ⟨rfl, hd3⟩ | ⟨hk2, hd4, hkd'⟩
  · exact h2 n d X hX hd3 c hc hsm hcyc hoff hfin hnb hchart hsup
  · exact h3 n d X hX k hk2 hd4 hkd' c hc hsm hcyc hoff hfin hnb hchart hsup

end OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1

import OMAReductions.R_Erdos104_erdos_104_R2_H3_R1

namespace OMA.R_Erdos104_erdos_104_R2_H3_R1_H2_R1

open Finset EuclideanGeometry
open scoped Classical

def H1 : Prop :=
  ∀ (K : ℕ) (δ : ℝ), K ≤ 2 → 0 < δ →
    ∀ P C : Finset ℝ²,
      (∀ c ∈ C, 3 ≤ (P.filter (fun p => dist p c = 1)).card ∧
        (P.filter (fun p => dist p c = 1)).card ≤ K) →
      (C.card : ℝ) ≤ δ * (P.card : ℝ) ^ 2

def H2 : Prop :=
  ∀ (K : ℕ) (δ : ℝ), 3 ≤ K → 0 < δ → ∃ N : ℕ, 3 ≤ N ∧ ∀ P C : Finset ℝ², N ≤ P.card →
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      (C.filter (fun c => dist p c = 1 ∧ dist q c = 1)).card ≤ 2) →
    (∀ c ∈ C, 3 ≤ (P.filter (fun p => dist p c = 1)).card ∧
      (P.filter (fun p => dist p c = 1)).card ≤ K) →
    (∀ p ∈ P, δ * (P.card : ℝ) ≤ ((C.filter (fun c => dist p c = 1)).card : ℝ)) →
    (C.card : ℝ) ≤ δ * (P.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos104_erdos_104_R2_H3_R1.H2 := by
  intro h1 h2 K δ hδ
  by_cases hK : K ≤ 2
  · exact ⟨0, fun P C _ _ hC _ => h1 K δ hK hδ P C hC⟩
  · obtain ⟨N, _, hN⟩ := h2 K δ (by omega) hδ
    exact ⟨N, hN⟩

end OMA.R_Erdos104_erdos_104_R2_H3_R1_H2_R1

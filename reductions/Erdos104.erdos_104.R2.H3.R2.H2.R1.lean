import OMAReductions.R_Erdos104_erdos_104_R2_H3_R2

namespace OMA.R_Erdos104_erdos_104_R2_H3_R2_H2_R1

open Finset EuclideanGeometry
open scoped Classical

def H1 : Prop :=
  ∀ (η : ℝ) (P C : Finset ℝ²), 0 < η →
    (∀ c ∈ C, 3 ≤ (P.filter (fun p => dist p c = 1)).card) →
    (C.Nonempty → 3 ≤ P.card) ∧ (C = ∅ → (C.card : ℝ) ≤ η * (P.card : ℝ) ^ 2)

def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, 3 ≤ N ∧
    ∀ P C : Finset ℝ², N ≤ P.card → C.Nonempty →
      (∀ p ∈ P, IsAlgebraic ℚ (p 0) ∧ IsAlgebraic ℚ (p 1)) →
      (∀ c ∈ C, IsAlgebraic ℚ (c 0) ∧ IsAlgebraic ℚ (c 1)) →
      (∀ p1 ∈ P, ∀ p2 ∈ P, p1 ≠ p2 →
        (C.filter (fun c => dist p1 c = 1 ∧ dist p2 c = 1)).card ≤ 2) →
      (∀ c ∈ C, 3 ≤ (P.filter (fun p => dist p c = 1)).card) →
      (∀ p ∈ P, η * (P.card : ℝ) ≤ (C.filter (fun c => dist p c = 1)).card) →
      (C.card : ℝ) ≤ η * (P.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos104_erdos_104_R2_H3_R2.H2 := by
  intro h1 h2 η hη
  obtain ⟨N, _, hN⟩ := h2 η hη
  refine ⟨N, fun P C hPN hPalg hCalg hpair hC3 hdeg => ?_⟩
  rcases C.eq_empty_or_nonempty with hC0 | hCne
  · exact (h1 η P C hη hC3).2 hC0
  · exact hN P C hPN hCne hPalg hCalg hpair hC3 hdeg

end OMA.R_Erdos104_erdos_104_R2_H3_R2_H2_R1

import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ β : ℝ, 0 < β → ∃ m : ℕ, (1 : ℝ) / (2 : ℝ) ^ m ≤ β

def H2 : Prop :=
  ∀ m : ℕ, ∃ d k b N : ℕ,
    ∀ A B C : Finset ℝ², ∀ E : Finset (ℝ² × ℝ² × ℝ²),
    let U := A ∪ B ∪ C
    let inside := fun (S : Finset ℝ²) => E.filter (fun e => e.1 ∈ S ∧ e.2.1 ∈ S ∧ e.2.2 ∈ S)
    let rho := fun (S : Finset ℝ²) => ((inside S).card : ℝ) / (S.card : ℝ) ^ 2
    Disjoint A B → Disjoint A C → Disjoint B C →
    (∀ e ∈ E, e.1 ∈ A ∧ e.2.1 ∈ B ∧ e.2.2 ∈ C ∧ e.1 0 < e.2.1 0 ∧ e.2.1 0 < e.2.2 0 ∧
      (e.2.1 0 - e.1 0) * (e.2.2 1 - e.1 1) = (e.2.1 1 - e.1 1) * (e.2.2 0 - e.1 0)) →
    (E : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => (e.1, e.2.1)) →
    (E : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => (e.1, e.2.2)) →
    (E : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => (e.2.1, e.2.2)) →
    NonCollinearFor 5 (U : Set ℝ²) →
    ∀ S ⊆ U, N ≤ S.card → (1 : ℝ) / (2 : ℝ) ^ m ≤ rho S → rho S < 11 / 100 →
    (∀ T ⊆ S, S.card ≤ (k + 1) * T.card → rho T < rho S + 1 / ((b : ℝ) + 1)) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      S.card ≤ (k + 1) * (S.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 →
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 β hβ
  rcases h1 β hβ with ⟨m, hm⟩
  rcases h2 m with ⟨d, k, b, N, hbody⟩
  refine ⟨d, k, b, N, fun A B C E => ?_⟩
  dsimp only
  intro hAB hAC hBC hE hi1 hi2 hi3 hnc S hSU hN hrho1 hrho2 hreg
  specialize hbody A B C E
  dsimp only at hbody
  exact hbody hAB hAC hBC hE hi1 hi2 hi3 hnc S hSU hN (le_trans hm hrho1) hrho2 hreg

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1

import OMAReductions.R_Erdos159_erdos_159_R1_H1_R2

open Finset SimpleGraph
open scoped BigOperators Classical

namespace OMA.R_Erdos159_erdos_159_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ (n m : ℕ) (G : SimpleGraph (Fin m)) (S : Finset (Fin m)), 1 ≤ n →
    ¬ (completeGraph (Fin n)).IsContained Gᶜ →
    (∀ x ∈ S, S.card ≤ 16 * n * ((S.filter (G.Adj x)).card + 1)) →
    (∀ B ⊆ S, ¬ G.IsNClique 3 B) →
    (∀ I : Finset (Fin m), G.IsIndepSet (I : Set (Fin m)) → I.card < n) ∧
    (∀ x ∈ S, (S.filter (G.Adj x)).card < n) ∧
    S.card ≤ 16 * n ^ 2 ∧
    (S.Nonempty → 2 ≤ n)

def H2 : Prop :=
  ∃ ε A : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)) (S : Finset (Fin m)), 2 ≤ n → S.Nonempty →
      S.card ≤ 16 * n ^ 2 →
      ¬ (cycleGraph 4).IsContained G → ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∀ x ∈ S, S.card ≤ 16 * n * ((S.filter (G.Adj x)).card + 1) ∧
        (S.filter (G.Adj x)).card < n) →
      (∀ B ⊆ S, ¬ G.IsNClique 3 B) →
      ∃ I : Finset (Fin m), I ⊆ S ∧ G.IsIndepSet (I : Set (Fin m)) ∧ I.card ≤ n ∧
        ((S.filter fun v : Fin m =>
          ((I.filter (G.Adj v)).offDiag.card : ℝ) < (n : ℝ) ^ ε).card : ℝ) ≤
          A * (n : ℝ) ^ (2 - ε)

theorem main : H1 → H2 → OMA.R_Erdos159_erdos_159_R1_H1_R2.H2 := by
  intro h1 h2
  rcases h2 with ⟨ε, A, hε0, hε1, hA1, hall⟩
  refine ⟨ε, A, hε0, hε1, hA1, ?_⟩
  intro n m G S hn hC4 hKn hdeg htf
  by_cases hS : S.Nonempty
  · rcases h1 n m G S hn hKn (fun x hx => (hdeg x hx).1) htf with ⟨_, hnbr, hScard, hn2⟩
    exact hall n m G S (hn2 hS) hS hScard hC4 hKn
      (fun x hx => ⟨(hdeg x hx).1, hnbr x hx⟩) htf
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    refine ⟨∅, Finset.empty_subset _, by simp [SimpleGraph.IsIndepSet], Nat.zero_le n, ?_⟩
    simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    positivity

end OMA.R_Erdos159_erdos_159_R1_H1_R2_H2_R1

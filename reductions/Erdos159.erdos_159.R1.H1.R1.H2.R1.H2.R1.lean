import OMAReductions.R_Erdos159_erdos_159_R1_H1_R1_H2_R1

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos159_erdos_159_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (n m : ℕ) (G : SimpleGraph (Fin m)) (S : Finset (Fin m)), 2 ≤ n →
    (∀ x ∈ S, S.card ≤ 16 * n * ((S.filter (G.Adj x)).card + 1) ∧
      Nat.sqrt n < (S.filter (G.Adj x)).card + 1 ∧
      4 * (S.filter (G.Adj x)).card < n) →
    (S.Nonempty → 13 ≤ n) ∧ S.card ≤ 4 * n * (n + 3)

def H2 : Prop :=
  ∃ k A : ℕ, 1 ≤ k ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)) (S : Finset (Fin m)), 13 ≤ n →
      S.Nonempty → S.card ≤ 4 * n * (n + 3) →
      ¬ (cycleGraph 4).IsContained G → ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∀ x ∈ S, S.card ≤ 16 * n * ((S.filter (G.Adj x)).card + 1) ∧
        Nat.sqrt n < (S.filter (G.Adj x)).card + 1 ∧
        4 * (S.filter (G.Adj x)).card < n) →
      (∀ B ⊆ S, ¬ G.IsNClique 3 B) →
      S.card ^ k ≤ A ^ k * n ^ (2 * k - 1)

theorem main : H1 → H2 → OMA.R_Erdos159_erdos_159_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  rcases h2 with ⟨k, A, hk, hA, hall⟩
  refine ⟨k, A, hk, hA, fun n m G S hn hC4 hKn hdeg htf => ?_⟩
  by_cases hne : S.Nonempty
  · rcases h1 n m G S hn hdeg with ⟨hn13, hScard⟩
    exact hall n m G S (hn13 hne) hne hScard hC4 hKn hdeg htf
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, zero_pow (by omega)]
    exact Nat.zero_le _

end OMA.R_Erdos159_erdos_159_R1_H1_R1_H2_R1_H2_R1

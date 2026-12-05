import OMAReductions.R_Erdos159_erdos_159_R1_H1_R1_H2_R1

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos159_erdos_159_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (n m : ℕ) (G : SimpleGraph (Fin m)) (S : Finset (Fin m)), 2 ≤ n →
    ¬ (completeGraph (Fin n)).IsContained Gᶜ →
    (∀ x ∈ S, S.card ≤ 16 * n * ((S.filter (G.Adj x)).card + 1)) →
    (∀ B ⊆ S, ¬ G.IsNClique 3 B) →
    (∀ x ∈ S, (S.filter (G.Adj x)).card < n) ∧ S.card ≤ 16 * n ^ 2

def H2 : Prop :=
  ∃ k A : ℕ, 1 ≤ k ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)) (S : Finset (Fin m)), 2 ≤ n →
      S.Nonempty → S.card ≤ 16 * n ^ 2 →
      ¬ (cycleGraph 4).IsContained G → ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∀ x ∈ S, S.card ≤ 16 * n * ((S.filter (G.Adj x)).card + 1) ∧
        (S.filter (G.Adj x)).card < n ∧
        Nat.sqrt n < (S.filter (G.Adj x)).card + 1) →
      (∀ B ⊆ S, ¬ G.IsNClique 3 B) →
      (∃ x ∈ S, n ≤ 4 * (S.filter (G.Adj x)).card) →
      S.card ^ k ≤ A ^ k * n ^ (2 * k - 1)

theorem main : H1 → H2 → OMA.R_Erdos159_erdos_159_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2
  rcases h2 with ⟨k, A, hk, hA, hall⟩
  refine ⟨k, A, hk, hA, ?_⟩
  intro n m G S hn hC4 hKn hdeg htf hbig
  rcases h1 n m G S hn hKn (fun x hx => (hdeg x hx).1) htf with ⟨hnbr, hScard⟩
  have hne : S.Nonempty := by rcases hbig with ⟨x, hx, _⟩; exact ⟨x, hx⟩
  exact hall n m G S hn hne hScard hC4 hKn
    (fun x hx => ⟨(hdeg x hx).1, hnbr x hx, (hdeg x hx).2.2⟩) htf hbig

end OMA.R_Erdos159_erdos_159_R1_H1_R1_H2_R1_H1_R1

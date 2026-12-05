import OMAReductions.R_Erdos159_erdos_159_R1_H2_R1

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos159_erdos_159_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (n m : ℕ) (G : SimpleGraph (Fin m)) (S : Finset (Fin m)), 1 ≤ n → S.Nonempty →
    (∀ x ∈ S, S.card ≤ 16 * n * ((S.filter (G.Adj x)).card + 1) ∧
      (S.filter (G.Adj x)).card ≤ 2 * (n - 1)) →
    1 ≤ m ∧ S.card ≤ 32 * n ^ 2

def H2 : Prop :=
  ∃ k A : ℕ, 1 ≤ k ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)) (S : Finset (Fin m)), 1 ≤ n → 1 ≤ m →
      S.Nonempty → S.card ≤ 32 * n ^ 2 →
      ¬ (cycleGraph 4).IsContained G → ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∀ x ∈ S, S.card ≤ 16 * n * ((S.filter (G.Adj x)).card + 1) ∧
        (S.filter (G.Adj x)).card ≤ 2 * (n - 1)) →
      (∃ F : Finset (Finset (Fin m)), S.card ≤ 2 * (F.biUnion id).card ∧
        (∀ B ∈ F, B ⊆ S ∧ G.IsNClique 3 B) ∧
        (∀ U ∈ F, ∀ W ∈ F, U ≠ W → Disjoint U W ∧
          ∀ a ∈ U, ∀ c ∈ U, ∀ b ∈ W, ∀ d ∈ W,
            G.Adj a b → G.Adj c d → a = c ∧ b = d)) →
      S.card ^ k ≤ A ^ k * n ^ (2 * k - 1)

theorem main : H1 → H2 → OMA.R_Erdos159_erdos_159_R1_H2_R1.H2 := by
  intro h1 h2
  rcases h2 with ⟨k, A, hk, hA, hbody⟩
  refine ⟨k, A, hk, hA, fun n m G S hn hc4 hkn hdeg hF => ?_⟩
  by_cases hne : S.Nonempty
  · rcases h1 n m G S hn hne hdeg with ⟨hm1, hSbd⟩
    exact hbody n m G S hn hm1 hne hSbd hc4 hkn hdeg hF
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    rw [Finset.card_empty, zero_pow (by omega : k ≠ 0)]
    exact Nat.zero_le _

end OMA.R_Erdos159_erdos_159_R1_H2_R1_H2_R1

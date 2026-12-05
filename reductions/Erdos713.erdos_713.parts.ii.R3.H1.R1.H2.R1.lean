import OMAReductions.R_Erdos713_erdos_713_parts_ii_R3_H1_R1

open Filter Asymptotics SimpleGraph Finset
open scoped Classical BigOperators

namespace OMA.R_Erdos713_erdos_713_parts_ii_R3_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (r : ℕ) (F : SimpleGraph (Fin r)),
    F.IsBipartite → ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ F →
    ¬ F.IsAcyclic → (∀ v, ¬ F.IsIsolated v) →
    ¬ (F.Connected ∧
      ∀ v : Fin r, ¬ ∃ a b c : Fin r, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ F.Adj v a ∧ F.Adj v b ∧ F.Adj v c) →
    (¬ F.Connected ∧ 8 ≤ r) ∨ (F.Connected ∧ ∃ v : Fin r, 3 ≤ F.degree v)

def H2 : Prop :=
  ∀ (r : ℕ) (F : SimpleGraph (Fin r)), 8 ≤ r → F.IsBipartite →
    ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ F →
    ¬ F.IsAcyclic → (∀ v, ¬ F.IsIsolated v) → ¬ F.Connected →
    ∀ α : ℝ, 1 < α → α < 3 / 2 →
      (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      ¬ (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F →
        s + J.edgeFinset.card < r + F.edgeFinset.card →
        (fun n : ℕ => (extremalNumber n J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α)) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F → 2 ≤ J.edgeFinset.card →
        (2 : ℝ) - ((s - 2 : ℕ) : ℝ) / ((J.edgeFinset.card - 1 : ℕ) : ℝ) < α) →
      (∀ (R : Finset (Fin r)) (t : ℕ), 0 < t →
        (∀ ⦃u v⦄, F.Adj u v → (u ∈ R ↔ v ∉ R)) →
        ∀ E : Finset {v : Fin r // v ∉ R}, E.card ≤ t →
          (∀ v ∉ E, F.degree v.val ≤ t) → α < 2 - 1 / (t : ℝ)) →
      α ∈ Set.range ((↑) : ℚ → ℝ)

def H3 : Prop :=
  ∀ (r : ℕ) (F : SimpleGraph (Fin r)), 6 ≤ r → F.IsBipartite →
    ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ F →
    ¬ F.IsAcyclic → (∀ v, ¬ F.IsIsolated v) →
    F.Connected → (∃ v : Fin r, 3 ≤ F.degree v) →
    ∀ α : ℝ, 1 < α → α < 3 / 2 →
      (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      ¬ (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F →
        s + J.edgeFinset.card < r + F.edgeFinset.card →
        (fun n : ℕ => (extremalNumber n J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α)) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F → 2 ≤ J.edgeFinset.card →
        (2 : ℝ) - ((s - 2 : ℕ) : ℝ) / ((J.edgeFinset.card - 1 : ℕ) : ℝ) < α) →
      (∀ (R : Finset (Fin r)) (t : ℕ), 0 < t →
        (∀ ⦃u v⦄, F.Adj u v → (u ∈ R ↔ v ∉ R)) →
        ∀ E : Finset {v : Fin r // v ∉ R}, E.card ≤ t →
          (∀ v ∉ E, F.degree v.val ≤ t) → α < 2 - 1 / (t : ℝ)) →
      α ∈ Set.range ((↑) : ℚ → ℝ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos713_erdos_713_parts_ii_R3_H1_R1.H2 := by
  intro h1 h2 h3
  intro r F hr hbip hC4 hacyc hiso hnot α hα1 hα2 hO hno hmin hbal hbd
  rcases h1 r F hbip hC4 hacyc hiso hnot with ⟨hdisc, hr8⟩ | ⟨hconn, hdeg⟩
  · exact h2 r F hr8 hbip hC4 hacyc hiso hdisc α hα1 hα2 hO hno hmin hbal hbd
  · exact h3 r F hr hbip hC4 hacyc hiso hconn hdeg α hα1 hα2 hO hno hmin hbal hbd

end OMA.R_Erdos713_erdos_713_parts_ii_R3_H1_R1_H2_R1

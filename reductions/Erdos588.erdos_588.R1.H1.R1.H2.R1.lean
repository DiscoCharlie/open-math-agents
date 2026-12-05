import OMAReductions.R_Erdos588_erdos_588_R1_H1_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Filter Asymptotics
open scoped Classical

namespace OMA.R_Erdos588_erdos_588_R1_H1_R1_H2_R1

def H1 : Prop :=
  (∀ η₀ : ℝ, 0 < η₀ → ∃ r : ℕ, (1 : ℝ) / (2 : ℝ) ^ r ≤ η₀) ∧
  (∀ a b d : ℝˣ, (a : ℝ) + (b : ℝ) = 1 → d = b / a →
    (a : ℝ) ≠ 1 ∧ (b : ℝ) ≠ 1 ∧ (d : ℝ) ≠ -1)

def H2 : Prop :=
  ∀ k r : ℕ, 4 ≤ k → ∃ m D : ℕ, 1 ≤ D ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → 1 ≤ S.card → NonCollinearFor (k + 1) (S : Set ℝ²) →
    ∀ T₀ : Finset (S × S × S), ExplicitDisjoint T₀ →
      ((1 : ℝ) / (2 : ℝ) ^ r) * (S.card : ℝ) ^ 2 ≤ T₀.card → T₀.Nonempty →
      (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor k (S : Set ℝ²)) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₀, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2 ∧
        (a e.1 e.2.2 : ℝ) ≠ 1 ∧ (b e.2.1 e.2.2 : ℝ) ≠ 1 ∧ (d e.1 e.2.1 : ℝ) ≠ -1) →
    ∃ T : Finset (S × S × S), T ⊆ T₀ ∧ ((1 : ℝ) / (D : ℝ)) * (S.card : ℝ) ^ 2 ≤ T.card ∧
      ∃ K : Finset ℝˣ, K.card ≤ m ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
        (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K

theorem main : H1 → H2 → OMA.R_Erdos588_erdos_588_R1_H1_R1.H2 := by
  intro h1 h2
  rcases h1 with ⟨hdyad, hunit⟩
  intro k hk η₀ hη₀
  rcases hdyad η₀ hη₀ with ⟨r, hr⟩
  rcases h2 k r hk with ⟨m, D, hD, N, hN⟩
  refine ⟨m, 1 / (D : ℝ), by positivity, max N 1, ?_⟩
  intro S hS hnc T₀ hdisj hT₀ hinj hlines a b d habd
  have hSN : N ≤ S.card := le_trans (le_max_left _ _) hS
  have hS1 : 1 ≤ S.card := le_trans (le_max_right _ _) hS
  have hT₀_dyad : ((1 : ℝ) / (2 : ℝ) ^ r) * (S.card : ℝ) ^ 2 ≤ T₀.card :=
    le_trans (mul_le_mul_of_nonneg_right hr (sq_nonneg _)) hT₀
  have hT₀_ne : T₀.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hpos : (0 : ℝ) < ((1 : ℝ) / (2 : ℝ) ^ r) * (S.card : ℝ) ^ 2 := by
      have hSr : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS1
      positivity
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hT₀_dyad
    linarith
  have habd' : ∀ e ∈ T₀, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
      (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
      d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2 ∧
      (a e.1 e.2.2 : ℝ) ≠ 1 ∧ (b e.2.1 e.2.2 : ℝ) ≠ 1 ∧ (d e.1 e.2.1 : ℝ) ≠ -1 := by
    intro e he
    rcases habd e he with ⟨h1', h2', h3'⟩
    rcases hunit (a e.1 e.2.2) (b e.2.1 e.2.2) (d e.1 e.2.1) h1' h3' with ⟨ha1, hb1, hd1⟩
    exact ⟨h1', h2', h3', ha1, hb1, hd1⟩
  exact hN S hSN hS1 hnc T₀ hdisj hT₀_dyad hT₀_ne hinj hlines a b d habd'

end OMA.R_Erdos588_erdos_588_R1_H1_R1_H2_R1

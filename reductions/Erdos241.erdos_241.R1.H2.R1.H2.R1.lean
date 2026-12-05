import OMAReductions.R_Erdos241_erdos_241_R1_H2_R1

open Finset Filter Asymptotics

namespace OMA.R_Erdos241_erdos_241_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Icc 1 N →
    (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v) →
    (¬ ∃ L : ℕ, A ⊆ Icc L (L + N / 32)) →
    2 ≤ A.card ∧ (∃ x ∈ A, ∃ y ∈ A, N / 32 < y - x) ∧ Nat.choose A.card 3 ≤ 3 * N

def H2 : Prop :=
  ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ (∀ N, 0 ≤ ε N) ∧
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Icc 1 N →
      2 ≤ A.card → (∃ x ∈ A, ∃ y ∈ A, N / 32 < y - x) → Nat.choose A.card 3 ≤ 3 * N →
      (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
        (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v) →
      (¬ ∃ L : ℕ, A ⊆ Icc L (L + N / 32)) →
      (A.card : ℝ) ≤ (1 + ε N) * (N : ℝ) ^ ((1 : ℝ) / 3)

theorem main : H1 → H2 → OMA.R_Erdos241_erdos_241_R1_H2_R1.H2 := by
  intro h1 h2
  rcases h2 with ⟨ε, hεo, hε0, hev⟩
  refine ⟨ε, hεo, hε0, ?_⟩
  filter_upwards [hev] with N hN
  intro A hA hB3 hspread
  rcases h1 N A hA hB3 hspread with ⟨hcard2, hgap, hch⟩
  exact hN A hA hcard2 hgap hch hB3 hspread

end OMA.R_Erdos241_erdos_241_R1_H2_R1_H2_R1

import OMAReductions.R_Erdos661_erdos_661_R1_H1_R1

open Filter

namespace OMA.R_Erdos661_erdos_661_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ j : ℕ, k ≤ 2 ^ j

def H2 : Prop :=
  ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
    let I := Fin (2 * n)
    ∃ (G : Matrix (I ⊕ I) (I ⊕ I) ℝ) (D : Finset ℝ),
      G.PosSemidef ∧ G.rank ≤ 2 ∧
      ((2 ^ j) * D.card) ^ 2 * (Nat.log 2 n + 1) ≤ n ^ 2 ∧
      let q (i j : I ⊕ I) := G i i + G j j - 2 * G i j
      (∀ i j, i ≠ j → 0 < q i j) ∧
      ∀ M : Finset (I × I), Set.InjOn Prod.fst (M : Set (I × I)) →
        Set.InjOn Prod.snd (M : Set (I × I)) →
        (∀ e ∈ M, q (.inl e.1) (.inr e.2) ∉ D) → M.card ≤ n

theorem main : H1 → H2 → OMA.R_Erdos661_erdos_661_R1_H1_R1.H2 := by
  intro h1 h2 k hk
  rcases h1 k hk with ⟨j, hj⟩
  filter_upwards [h2 j] with n hn
  dsimp only at hn ⊢
  rcases hn with ⟨G, D, hpsd, hrank, hD, hpos, hM⟩
  refine ⟨G, D, hpsd, hrank, ?_, hpos, hM⟩
  have h1 : (k * D.card) ^ 2 ≤ (2 ^ j * D.card) ^ 2 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_right D.card hj) 2
  exact le_trans (Nat.mul_le_mul_right _ h1) hD

end OMA.R_Erdos661_erdos_661_R1_H1_R1_H2_R1

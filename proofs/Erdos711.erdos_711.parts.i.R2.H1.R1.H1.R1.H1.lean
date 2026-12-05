import OMAReductions.R_Erdos711_erdos_711_parts_i_R2_H1_R1_H1_R1

theorem OMA.solution :
    OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R1_H1_R1.H1 := by
  constructor
  · intro m L d hd
    let f : ℕ → ℕ := fun j => (m / d + 1 + j) * d
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ h
      have h1 : m / d + 1 + j₁ = m / d + 1 + j₂ := Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) h
      omega
    have hsub : (Finset.range ((L - 1) / d)).image f ⊆
        (Finset.Ioo m (m + L)).filter (fun a => d ∣ a) := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_Ioo]
      dsimp only [f]
      refine ⟨⟨?_, ?_⟩, dvd_mul_left d _⟩
      · have hmd : m < (m / d + 1) * d := by
          have := Nat.div_add_mod m d
          have hlt := Nat.mod_lt m (by omega : 0 < d)
          nlinarith
        nlinarith
      · have hLpos : 1 ≤ L := by
          by_contra h0
          have hL0 : L = 0 := by omega
          subst hL0
          simp at hj
        have hmd : (m / d) * d ≤ m := Nat.div_mul_le_self m d
        have hjd : (j + 1) * d ≤ L - 1 := by
          have hle : j + 1 ≤ (L - 1) / d := by omega
          exact le_trans (Nat.mul_le_mul_right d hle) (Nat.div_mul_le_self (L - 1) d)
        have hmul : (m / d + 1 + j) * d = (m / d) * d + (j + 1) * d := by ring
        omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range] at hcard
    exact hcard
  · intro ε hε n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hrpow : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    rw [Real.rpow_one] at hrpow
    exact Nat.le_floor hrpow

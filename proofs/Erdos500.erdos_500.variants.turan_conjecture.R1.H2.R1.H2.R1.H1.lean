import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H2_R1

/-!
# Proof of `Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H2.R1.H1`

Transfers pure-`ℕ` dyadic simultaneous induced removal to real `η, δ` parameters.
-/

theorem OMA.solution :
    OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro hdyad η hη
  set m : ℕ := ⌈η⁻¹⌉₊
  have hinv_le : (1 : ℝ) / (2 : ℝ) ^ (m + 1) ≤ η := by
    have h1 : η⁻¹ ≤ (m : ℝ) := Nat.le_ceil η⁻¹
    have h2 : (m : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast (Nat.le_succ m).trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := m + 1)))
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    rw [div_le_iff₀ h2pos]
    have h := mul_le_mul_of_nonneg_left (h1.trans h2) hη.le
    rw [mul_inv_cancel₀ hη.ne'] at h
    linarith
  obtain ⟨D, N, hD, hcore⟩ := hdyad m
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  refine ⟨1 / (D : ℝ), by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max N 4, fun n hn H hH hnoK4 hN1_real => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left N 4) hn
  have hn4 : 4 ≤ n := le_trans (le_max_right N 4) hn
  have hN1_nat :
      D * (((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 1)).card ≤ n.choose 4 := by
    have hmul : (D : ℝ) * ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) ≤ (n.choose 4 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hN1_real hD_pos.le
      rw [← mul_assoc, mul_one_div_cancel hD_pos.ne', one_mul] at h
      exact h
    exact_mod_cast hmul
  obtain ⟨G, hG_sub, hG_noK4, hG_no1, hedit⟩ := hcore n hnN hn4 H hH hnoK4 hN1_nat
  refine ⟨G, hG_sub, hG_noK4, hG_no1, ?_⟩
  have hedit_real : (2 : ℝ) ^ (m + 1) * (((H \ G).card : ℝ) + ((G \ H).card : ℝ)) ≤
      (n.choose 3 : ℝ) := by
    exact_mod_cast hedit
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  have hstep : (((H \ G).card : ℝ) + ((G \ H).card : ℝ)) ≤
      (1 / (2 : ℝ) ^ (m + 1)) * (n.choose 3 : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ h2pos]
    linarith
  exact hstep.trans (mul_le_mul_of_nonneg_right hinv_le (Nat.cast_nonneg _))

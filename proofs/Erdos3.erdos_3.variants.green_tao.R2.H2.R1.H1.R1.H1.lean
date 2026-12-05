import OMAReductions.R_Erdos3_erdos_3_variants_green_tao_R2_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_green_tao_R2_H2_R1_H1_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro κ hκ
    rcases exists_nat_gt κ⁻¹ with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hpow : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
    have hlt : κ⁻¹ < (2 : ℝ) ^ m := lt_trans hm hpow
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hlt.le hκ.le
    rwa [mul_inv_cancel₀ hκ.ne'] at this
  · intro K
    exact ⟨K, le_of_lt (Nat.lt_two_pow_self (n := K))⟩
  · intro N S hN hS
    have hcard : S.card ≤ N := by
      calc S.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hS
        _ = N := by simp
    refine ⟨?_, ?_⟩
    · rw [div_le_one (by positivity)]; exact_mod_cast hcard
    · intro c C hC hSc
      rw [hSc, Nat.cast_zero]
      have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      exact mul_nonneg hC.le (mul_nonneg (Nat.cast_nonneg N) (Real.rpow_nonneg hlog.le (-c)))

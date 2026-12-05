import OMAReductions.R_Erdos588_erdos_588_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos588_erdos_588_R1_H1_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro η₀ hη₀
    rcases exists_nat_gt η₀⁻¹ with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have hpow : (r : ℝ) < (2 : ℝ) ^ r := by exact_mod_cast Nat.lt_two_pow_self (n := r)
    have hlt : η₀⁻¹ < (2 : ℝ) ^ r := lt_trans hr hpow
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hlt.le hη₀.le
    rwa [mul_inv_cancel₀ hη₀.ne'] at this
  · intro a b d hab hd
    have ha0 : (a : ℝ) ≠ 0 := a.ne_zero
    have hb0 : (b : ℝ) ≠ 0 := b.ne_zero
    refine ⟨by intro h; apply hb0; linarith, by intro h; apply ha0; linarith, ?_⟩
    intro hd1
    have hd_val : (d : ℝ) = (b : ℝ) / (a : ℝ) := by
      rw [hd]; simp
    rw [hd1] at hd_val
    have hba : (b : ℝ) = -(a : ℝ) := by
      have := (eq_div_iff ha0).mp hd_val
      linarith
    linarith

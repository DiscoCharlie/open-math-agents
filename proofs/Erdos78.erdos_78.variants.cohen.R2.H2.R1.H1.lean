import OMAReductions.R_Erdos78_erdos_78_variants_cohen_R2_H2_R1

open Real

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_cohen_R2_H2_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro δ hδ0 _
    rcases exists_nat_gt δ⁻¹ with ⟨k, hk⟩
    refine ⟨k + 1, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
    have hpow : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by
      have h1 : k < 2 ^ k := Nat.lt_two_pow_self (n := k)
      have h2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
      exact_mod_cast lt_of_lt_of_le h1 h2
    have hlt : δ⁻¹ < (2 : ℝ) ^ (k + 1) := lt_trans hk hpow
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hlt.le hδ0.le
    rwa [mul_inv_cancel₀ hδ0.ne'] at this
  · intro m f w hw1 hbias b
    have hsplit : (∑ z : Fin m → Bool, if f (List.ofFn z) = true then w z else 0) +
        (∑ z : Fin m → Bool, if f (List.ofFn z) = false then w z else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← hw1]
      refine Finset.sum_congr rfl fun z _ => ?_
      cases f (List.ofFn z) <;> simp
    rw [abs_le] at hbias
    cases b <;> linarith
  · intro m G δ hm2 hδ hle
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.sub_zero] at hle
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    have hlt : (m : ℝ) ^ (1 - δ) < (m : ℝ) := by
      calc (m : ℝ) ^ (1 - δ) < (m : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt hm1 (by linarith)
        _ = (m : ℝ) := Real.rpow_one _
    linarith

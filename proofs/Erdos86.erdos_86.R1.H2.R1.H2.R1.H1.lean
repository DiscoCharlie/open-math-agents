import OMAReductions.R_Erdos86_erdos_86_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R1_H2_R1_H2_R1.H1 := by
  intro hdyad δ hδ
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (1 : ℝ) / 2 ^ (r + 1) ≤ δ := by
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
    refine ⟨k, ?_⟩
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    rw [div_le_iff₀ hpos]
    have hpow : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by
      have hnat : k < 2 ^ (k + 1) :=
        lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k))
      exact_mod_cast hnat
    have h1 : 1 < δ * (k : ℝ) := by
      have := (div_lt_iff₀ hδ).mp hk
      linarith
    have h2 : δ * (k : ℝ) < δ * (2 : ℝ) ^ (k + 1) := mul_lt_mul_of_pos_left hpow hδ
    linarith
  obtain ⟨m, hm⟩ := hdyad r
  refine ⟨m, fun L R hL hR hfL hfR hmL hmR => ?_⟩
  obtain ⟨M, hMe, hMd, hbound⟩ := hm L R hL hR hfL hfR hmL hmR
  refine ⟨M, hMe, hMd, ?_⟩
  have hboundR : ((2 ^ (r + 1) : ℕ) : ℝ) * ((L.edgeSet.ncard : ℝ) + (R.edgeSet.ncard : ℝ) + (2 : ℝ) ^ m) ≤
      ((2 ^ r + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) * (2 : ℝ) ^ m + ((2 ^ (r + 1) : ℕ) : ℝ) * (M.card : ℝ) := by
    exact_mod_cast hbound
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (r + 1) := by positivity
  have hcast1 : ((2 ^ (r + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (r + 1) := by norm_cast
  have hcast2 : ((2 ^ r + 1 : ℕ) : ℝ) = (2 : ℝ) ^ r + 1 := by norm_cast
  rw [hcast1, hcast2] at hboundR
  have hdiv : ((2 : ℝ) ^ r + 1) / (2 : ℝ) ^ (r + 1) = 1 / 2 + 1 / (2 : ℝ) ^ (r + 1) := by
    rw [pow_succ]
    field_simp
  have hstep1 : (L.edgeSet.ncard : ℝ) + (R.edgeSet.ncard : ℝ) + (2 : ℝ) ^ m ≤
      (1 / 2 + 1 / (2 : ℝ) ^ (r + 1)) * ((m : ℝ) + 1) * (2 : ℝ) ^ m + (M.card : ℝ) := by
    have hle : (2 : ℝ) ^ (r + 1) * ((L.edgeSet.ncard : ℝ) + (R.edgeSet.ncard : ℝ) + (2 : ℝ) ^ m) ≤
        (2 : ℝ) ^ (r + 1) * ((1 / 2 + 1 / (2 : ℝ) ^ (r + 1)) * ((m : ℝ) + 1) * (2 : ℝ) ^ m + (M.card : ℝ)) := by
      have hmul : (2 : ℝ) ^ (r + 1) * (1 / 2 + 1 / (2 : ℝ) ^ (r + 1)) = (2 : ℝ) ^ r + 1 := by
        rw [← hdiv, mul_div_cancel₀ _ h2pos.ne']
      calc (2 : ℝ) ^ (r + 1) * ((L.edgeSet.ncard : ℝ) + (R.edgeSet.ncard : ℝ) + (2 : ℝ) ^ m)
          ≤ ((2 : ℝ) ^ r + 1) * ((m : ℝ) + 1) * (2 : ℝ) ^ m + (2 : ℝ) ^ (r + 1) * (M.card : ℝ) := hboundR
        _ = (2 : ℝ) ^ (r + 1) * ((1 / 2 + 1 / (2 : ℝ) ^ (r + 1)) * ((m : ℝ) + 1) * (2 : ℝ) ^ m + (M.card : ℝ)) := by
            rw [← hmul]; ring
    exact le_of_mul_le_mul_left hle h2pos
  have hmono : (1 / 2 + 1 / (2 : ℝ) ^ (r + 1)) * ((m : ℝ) + 1) * (2 : ℝ) ^ m ≤
      (1 / 2 + δ) * ((m : ℝ) + 1) * (2 : ℝ) ^ m := by
    have hnn : (0 : ℝ) ≤ ((m : ℝ) + 1) * (2 : ℝ) ^ m := by positivity
    have h1 : 1 / 2 + 1 / (2 : ℝ) ^ (r + 1) ≤ 1 / 2 + δ := by linarith
    have := mul_le_mul_of_nonneg_right h1 hnn
    linarith
  linarith

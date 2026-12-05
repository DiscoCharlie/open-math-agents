import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos67_erdos_67_R2_H2_R1.H1 := by
  intro g hZ C _
  obtain ⟨r, hr⟩ := exists_nat_gt C
  obtain ⟨d, m, hd, hm, hlt⟩ := hZ r
  refine ⟨d, m, hd, hm, ?_⟩
  have hcast : (∑ k ∈ Finset.Icc 1 m, (if g (k * d) then (1 : ℝ) else -1)) =
      ((∑ k ∈ Finset.Icc 1 m, (if g (k * d) then (1 : ℤ) else -1) : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> norm_num
  rw [hcast, ← Int.cast_abs]
  have hltR : ((2 ^ (r + 1) : ℤ) : ℝ) <
      ((|∑ k ∈ Finset.Icc 1 m, (if g (k * d) then (1 : ℤ) else -1)| : ℤ) : ℝ) := by
    exact_mod_cast hlt
  have hpow : (r : ℝ) < ((2 ^ (r + 1) : ℤ) : ℝ) := by
    have hnat : r < 2 ^ (r + 1) :=
      lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self r))
    exact_mod_cast hnat
  linarith

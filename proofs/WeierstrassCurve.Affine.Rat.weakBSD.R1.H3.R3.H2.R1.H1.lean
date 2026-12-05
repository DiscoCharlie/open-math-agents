import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R3_H2_R1

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R3_H2_R1.H1 := by
  intro E hE
  refine ⟨((E.isElliptic_iff.mp ‹E.IsElliptic›).ne_zero), ?_⟩
  intro hr s hs
  have hpos : (0 : ℝ) < s.re - 3 / 2 := by linarith
  obtain ⟨r, hr_lt⟩ : ∃ r : ℕ, (1 : ℝ) / 2 ^ (r + 1) < s.re - 3 / 2 := by
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (s.re - 3 / 2))
    refine ⟨m, ?_⟩
    have hm_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    rw [div_lt_iff₀ hm_pos]
    have hpow : (m : ℝ) < (2 : ℝ) ^ (m + 1) := by
      have hnat : m < 2 ^ (m + 1) := lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self m))
      exact_mod_cast hnat
    have h1 : 1 < (s.re - 3 / 2) * (m : ℝ) := (div_lt_iff₀ hpos).mp hm |> fun h => by linarith
    have h2 : (s.re - 3 / 2) * (m : ℝ) < (s.re - 3 / 2) * (2 : ℝ) ^ (m + 1) :=
      mul_lt_mul_of_pos_left hpow hpos
    linarith
  have hre : (((3 / 2 + (1 : ℝ) / 2 ^ (r + 1) : ℝ) : ℂ)).re ≤ s.re := by
    simp only [Complex.ofReal_re]
    linarith
  exact (hr r).of_re_le_re hre

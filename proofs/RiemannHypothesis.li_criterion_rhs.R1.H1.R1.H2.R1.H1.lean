import OMAReductions.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1_H2_R1

theorem OMA.solution :
    OMA.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1_H2_R1.H1 := by
  intro s hre1 hre2 him
  refine ⟨?_, ?_, ?_⟩
  · have hpos : (0 : ℝ) < s.re - 1 / 2 := by linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (s.re - 1 / 2))
    have hpow : (m : ℝ) < (2 : ℝ) ^ (m + 2) := by
      have h1 : m < 2 ^ (m + 2) := lt_trans (by omega : m < m + 2) Nat.lt_two_pow_self
      exact_mod_cast h1
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 2) := by positivity
    have hinv : 1 / (2 : ℝ) ^ (m + 2) ≤ s.re - 1 / 2 := by
      rw [div_le_iff₀ hpow_pos]
      have h2 : 1 / (s.re - 1 / 2) < (2 : ℝ) ^ (m + 2) := lt_trans hm hpow
      have h3 := (div_lt_iff₀ hpos).mp h2
      linarith
    let c : ℕ := ⌈s.im⌉₊
    have hc_pos : 0 < c := Nat.ceil_pos.mpr him
    refine ⟨m, c - 1, by linarith, ?_, ?_⟩
    · have hlt : (c : ℝ) < s.im + 1 := Nat.ceil_lt_add_one him.le
      have hsub : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]
      linarith
    · have hle : s.im ≤ (c : ℝ) := Nat.le_ceil s.im
      have hadd : ((c - 1 : ℕ) : ℝ) + 1 = (c : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]
        ring
      linarith
  · intro h1
    rw [h1] at hre2
    norm_num at hre2
  · intro n hn
    rw [hn] at hre1
    have hneg : (-(n : ℂ)).re = -(n : ℝ) := by simp
    rw [hneg] at hre1
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith

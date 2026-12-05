import OMAReductions.R_Erdos687_erdos_687_parts_iii_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos687_erdos_687_parts_iii_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro η hη
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / η)
    refine ⟨k, ?_⟩
    have hk_pow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [div_le_iff₀ hpow_pos]
    have h2 : 1 / η < (2 : ℝ) ^ k := lt_trans hk hk_pow
    have h3 := (div_lt_iff₀ hη).mp h2
    linarith
  · intro x hx
    have h2mem : 2 ∈ (Finset.range (x + 1)).filter Nat.Prime := by
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, Nat.prime_two⟩
    exact Finset.single_le_prod' (fun p hp => Nat.Prime.one_le (Finset.mem_filter.mp hp).2) h2mem
  · intro ε hε x hx
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
    have hx2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hrpow : (x : ℝ) ^ (1 : ℝ) ≤ (x : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [Real.rpow_one] at hrpow
    have hceil : (2 : ℝ) ≤ (⌈(x : ℝ) ^ (1 + ε)⌉₊ : ℝ) :=
      le_trans (le_trans hx2 hrpow) (Nat.le_ceil _)
    have hceil_nat : 2 ≤ ⌈(x : ℝ) ^ (1 + ε)⌉₊ := by exact_mod_cast hceil
    omega

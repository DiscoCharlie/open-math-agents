import OMAReductions.R_Erdos564_erdos_564_R2_H2_R2_H3_R1

/-!
# Proof of `Erdos564.erdos_564.R2.H2.R2.H3.R1.H1`

Transfers `2 ^ r ≤ U.card ^ K` in `ℕ` to `(2 : ℝ) ^ ((1 / K) * r) ≤ U.card` by taking `1 / K`-th
powers in `ℝ`.
-/

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R2_H2_R2_H3_R1.H1 := by
  rintro ⟨K, R₀, hK, hcore⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  refine ⟨1 / (K : ℝ), by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨R₀, fun r hr m s hrs hforce f => ?_⟩
  obtain ⟨U, hpow, hhom⟩ := hcore r hr m s hrs hforce f
  refine ⟨U, ?_, hhom⟩
  have hreal : ((2 : ℝ) ^ (r : ℝ)) ≤ ((U.card : ℝ) ^ (K : ℝ)) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast hpow
  have hroot := Real.rpow_le_rpow (by positivity) hreal (show (0 : ℝ) ≤ 1 / (K : ℝ) by positivity)
  rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (Nat.cast_nonneg _),
    mul_one_div_cancel hK_pos.ne', Real.rpow_one, mul_comm] at hroot
  exact hroot

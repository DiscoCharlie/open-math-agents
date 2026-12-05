import OMAReductions.R_Erdos604_erdos_604_variants_average_R2_H3_R1

/-!
# Proof of `Erdos604.erdos_604.variants.average.R2.H3.R1.H1`

Transfers pure-`ℕ` squared base-3 log pinned-distance bounds to `c * n / √(log n)` with
`c = 1 / K` via `Nat.log 3 n ≤ Real.log n`.
-/

private lemma log3_le_real_log {n : ℕ} (hn : 3 ≤ n) :
    (Nat.log 3 n : ℝ) ≤ Real.log (n : ℝ) := by
  have hpow : (3 : ℝ) ^ (Nat.log 3 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 3 (by omega)
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  calc
    (Nat.log 3 n : ℝ) = (Nat.log 3 n : ℝ) * 1 := (mul_one _).symm
    _ ≤ (Nat.log 3 n : ℝ) * Real.log 3 := mul_le_mul_of_nonneg_left hlog3 (Nat.cast_nonneg _)
    _ = Real.log ((3 : ℝ) ^ (Nat.log 3 n)) := (Real.log_pow 3 (Nat.log 3 n)).symm
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hpow

open Filter Finset EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos604_erdos_604_variants_average_R2_H3_R1.H1 := by
  rintro ⟨K, N, hK, hcore⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  refine ⟨1 / (K : ℝ), by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max N 3, fun n hn A hA hcol hbis hiso => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left N 3) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right N 3) hn
  obtain ⟨x, hxA, hsq⟩ := hcore n hnN hn3 A hA hcol hbis hiso
  refine ⟨x, hxA, ?_⟩
  have hlog3_pos_nat : 1 ≤ Nat.log 3 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hlog3_pos : (0 : ℝ) < (Nat.log 3 n : ℝ) := by exact_mod_cast (by omega : 0 < Nat.log 3 n)
  have hlog_le : (Nat.log 3 n : ℝ) ≤ Real.log (n : ℝ) := log3_le_real_log hn3
  have hsqrt3_pos : 0 < Real.sqrt (Nat.log 3 n : ℝ) := Real.sqrt_pos.mpr hlog3_pos
  have hsqrt_le : Real.sqrt (Nat.log 3 n : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) :=
    Real.sqrt_le_sqrt hlog_le
  have hreal : (n : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 * (Nat.log 3 n : ℝ) *
      (distinctDistancesFrom A x : ℝ) ^ 2 := by
    exact_mod_cast hsq
  have hlin : (n : ℝ) ≤ (K : ℝ) * Real.sqrt (Nat.log 3 n : ℝ) *
      (distinctDistancesFrom A x : ℝ) := by
    have hprod_sq : ((K : ℝ) * Real.sqrt (Nat.log 3 n : ℝ) *
        (distinctDistancesFrom A x : ℝ)) ^ 2 =
        (K : ℝ) ^ 2 * (Nat.log 3 n : ℝ) * (distinctDistancesFrom A x : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hlog3_pos.le]
    have hnn : 0 ≤ (K : ℝ) * Real.sqrt (Nat.log 3 n : ℝ) * (distinctDistancesFrom A x : ℝ) := by
      positivity
    rw [← Real.sqrt_sq (Nat.cast_nonneg n), ← Real.sqrt_sq hnn, hprod_sq]
    exact Real.sqrt_le_sqrt hreal
  have hstep : (1 / (K : ℝ)) * (n : ℝ) / Real.sqrt (Nat.log 3 n : ℝ) ≤
      (distinctDistancesFrom A x : ℝ) := by
    have hden : (0 : ℝ) < (K : ℝ) * Real.sqrt (Nat.log 3 n : ℝ) := mul_pos hK_pos hsqrt3_pos
    rw [show (1 / (K : ℝ)) * (n : ℝ) / Real.sqrt (Nat.log 3 n : ℝ) =
      (n : ℝ) / ((K : ℝ) * Real.sqrt (Nat.log 3 n : ℝ)) by ring]
    rw [div_le_iff₀ hden]
    linarith
  have hdiv_mono : (1 / (K : ℝ)) * (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) ≤
      (1 / (K : ℝ)) * (n : ℝ) / Real.sqrt (Nat.log 3 n : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hsqrt3_pos hsqrt_le
  exact hdiv_mono.trans hstep

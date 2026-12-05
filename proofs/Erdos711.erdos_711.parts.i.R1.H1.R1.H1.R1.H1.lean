import OMAReductions.R_Erdos711_erdos_711_parts_i_R1_H1_R1_H1_R1

/-!
# Proof of `Erdos711.erdos_711.parts.i.R1.H1.R1.H1.R1.H1`

Proves `0 < ⌊(n : ℝ) ^ (η / 4)⌋₊` and `0 < ⌊(n : ℝ) ^ η / (1 + Real.log n) ^ 2⌋₊` eventually
for every `η > 0`, using `isLittleO_log_rpow_atTop`.
-/

open Filter in
theorem OMA.solution : OMA.R_Erdos711_erdos_711_parts_i_R1_H1_R1_H1_R1.H1 := by
  intro η hη
  have hη2 : 0 < η / 2 := by linarith
  have ho : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ (η / 2)) :=
    isLittleO_log_rpow_atTop hη2
  have hbound : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (1 / 2 : ℝ) * ‖x ^ (η / 2)‖ :=
    ho.bound (by norm_num)
  have hgt2 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ (η / 2) :=
    (tendsto_rpow_atTop hη2).eventually_ge_atTop 2
  have hge1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ x := eventually_ge_atTop 1
  have hall_real : ∀ᶠ x : ℝ in atTop,
      (1 : ℝ) ≤ x ^ (η / 4) ∧ (1 : ℝ) ≤ x ^ η / (1 + Real.log x) ^ 2 := by
    filter_upwards [hbound, hgt2, hge1] with x hbx h2x h1x
    have hx_pos : (0 : ℝ) < x := by linarith
    have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg h1x
    have hrpow_nonneg : 0 ≤ x ^ (η / 2) := Real.rpow_nonneg hx_pos.le _
    rw [Real.norm_eq_abs, abs_of_nonneg hlog_nonneg,
      Real.norm_eq_abs, abs_of_nonneg hrpow_nonneg] at hbx
    have h1log_le : 1 + Real.log x ≤ x ^ (η / 2) := by linarith
    have h1log_pos : 0 < 1 + Real.log x := by linarith
    have hsq_le : (1 + Real.log x) ^ 2 ≤ x ^ η := by
      calc
        (1 + Real.log x) ^ 2 ≤ (x ^ (η / 2)) ^ 2 :=
          pow_le_pow_left₀ h1log_pos.le h1log_le 2
        _ = x ^ (η / 2 * 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
          norm_num
        _ = x ^ η := by ring_nf
    refine ⟨Real.one_le_rpow h1x (by linarith), ?_⟩
    rw [one_le_div (sq_pos_of_pos h1log_pos)]
    exact hsq_le
  have hall_nat : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) ≤ (n : ℝ) ^ (η / 4) ∧ (1 : ℝ) ≤ (n : ℝ) ^ η / (1 + Real.log (n : ℝ)) ^ 2 :=
    tendsto_natCast_atTop_atTop.eventually hall_real
  filter_upwards [hall_nat] with n ⟨hy1, hc1⟩
  exact ⟨Nat.floor_pos.mpr hy1, Nat.floor_pos.mpr hc1⟩

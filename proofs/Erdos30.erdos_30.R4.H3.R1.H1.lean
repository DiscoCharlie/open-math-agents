import OMAReductions.R_Erdos30_erdos_30_R4_H3_R1

/-!
# Proof of `Erdos30.erdos_30.R4.H3.R1.H1`

Transfers pure-`ℕ` dyadic excess bounds `(h((6 * s)^2) - 6 * s) ^ (2 ^ (m + 1)) ≤ 6 * s`
to the real sub-quarter-power bound `h((6 * s)^2) ≤ 6 * s + (6 * s) ^ δ`.
-/

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R4_H3_R1.H1 := by
  intro hdyad δ hδ_pos _hδ_lt
  set m : ℕ := ⌈δ⁻¹⌉₊
  have hinv_le : (1 : ℝ) / (2 : ℝ) ^ (m + 1) ≤ δ := by
    have h1 : δ⁻¹ ≤ (m : ℝ) := Nat.le_ceil δ⁻¹
    have h2 : (m : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast (Nat.le_succ m).trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := m + 1)))
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    rw [div_le_iff₀ h2pos]
    have h := mul_le_mul_of_nonneg_left (h1.trans h2) hδ_pos.le
    rw [mul_inv_cancel₀ hδ_pos.ne'] at h
    linarith
  obtain ⟨K, hK⟩ := hdyad m
  refine ⟨max K 1, fun s hs => ?_⟩
  have hsK : K ≤ s := le_trans (le_max_left K 1) hs
  have hs1 : 1 ≤ s := le_trans (le_max_right K 1) hs
  have h6s1 : (1 : ℝ) ≤ 6 * (s : ℝ) := by
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    linarith
  set e : ℕ := 2 ^ (m + 1)
  have he_pos : (0 : ℝ) < (e : ℝ) := by positivity
  by_cases hle : Erdos30.h ((6 * s) ^ 2) ≤ 6 * s
  · have hcast : (Erdos30.h ((6 * s) ^ 2) : ℝ) ≤ 6 * (s : ℝ) := by exact_mod_cast hle
    have hrpow_nonneg : (0 : ℝ) ≤ (6 * (s : ℝ)) ^ δ := Real.rpow_nonneg (by positivity) δ
    linarith
  · push_neg at hle
    have hpow : ((Erdos30.h ((6 * s) ^ 2) - 6 * s : ℕ) : ℝ) ^ (e : ℝ) ≤ (6 * (s : ℝ)) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hK s hsK
    have hroot : ((Erdos30.h ((6 * s) ^ 2) - 6 * s : ℕ) : ℝ) ≤
        (6 * (s : ℝ)) ^ ((1 : ℝ) / (e : ℝ)) := by
      have h := Real.rpow_le_rpow (by positivity) hpow (show (0 : ℝ) ≤ 1 / (e : ℝ) by positivity)
      rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel he_pos.ne', Real.rpow_one] at h
      exact h
    have hmono : (6 * (s : ℝ)) ^ ((1 : ℝ) / (e : ℝ)) ≤ (6 * (s : ℝ)) ^ δ := by
      apply Real.rpow_le_rpow_of_exponent_le h6s1
      simpa [e] using hinv_le
    have hsub : ((Erdos30.h ((6 * s) ^ 2) - 6 * s : ℕ) : ℝ) =
        (Erdos30.h ((6 * s) ^ 2) : ℝ) - 6 * (s : ℝ) := by
      rw [Nat.cast_sub hle.le, Nat.cast_mul, Nat.cast_ofNat]
    linarith

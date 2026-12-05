import OMAReductions.R_ComplexityTheory_P_ne_NP_R5_H3_R1

/-!
# Proof of `ComplexityTheory.P_ne_NP.R5.H3.R1.H1`

Raises `(T : ℝ) ≤ (C : ℝ) * (N : ℝ) ^ (1.01 : ℝ)` to the 100th power and casts back to `ℕ`.
-/

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R5_H3_R1.H1 := by
  intro T C N hle
  have h100 : ((T : ℝ) ^ (100 : ℕ)) ≤ ((C : ℝ) * (N : ℝ) ^ (1.01 : ℝ)) ^ (100 : ℕ) :=
    pow_le_pow_left₀ (Nat.cast_nonneg T) hle 100
  have hrhs : ((C : ℝ) * (N : ℝ) ^ (1.01 : ℝ)) ^ (100 : ℕ) =
      (C : ℝ) ^ (100 : ℕ) * (N : ℝ) ^ (101 : ℕ) := by
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1.01 : ℝ)) 100,
      ← Real.rpow_mul (Nat.cast_nonneg N)]
    have hexp : (1.01 : ℝ) * (100 : ℕ) = (101 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  rw [hrhs] at h100
  exact_mod_cast h100

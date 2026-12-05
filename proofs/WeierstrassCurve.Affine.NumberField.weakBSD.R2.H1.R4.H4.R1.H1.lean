import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R4_H4_R1

/-!
# Proof of `WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R4.H4.R1.H1`

Proves that `f =O[𝓝[>] 0] (x ^ N)` for all `N : ℕ` implies `f =O[𝓝[>] 0] (x ^ r)` for all
`r : ℝ`, using `x ^ N ≤ x ^ r` on `(0, 1)` whenever `r ≤ N`.
-/

open Filter Topology in
open scoped Asymptotics in
theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R4_H4_R1.H1 := by
  intro f hf r
  set N : ℕ := ⌈max r 0⌉₊
  have hrN : r ≤ (N : ℝ) := (le_max_left r 0).trans (Nat.le_ceil (max r 0))
  have hO_N := hf N
  have hpow_O : (fun x : ℝ ↦ x ^ N) =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ r) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hx.1.le N),
      abs_of_nonneg (Real.rpow_nonneg hx.1.le r)]
    rw [← Real.rpow_natCast x N]
    exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hrN
  exact hO_N.trans hpow_O

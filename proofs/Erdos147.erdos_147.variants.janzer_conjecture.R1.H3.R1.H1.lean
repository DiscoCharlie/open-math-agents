import OMAReductions.R_Erdos147_erdos_147_variants_janzer_conjecture_R1_H3_R1

/-!
# Proof of `Erdos147.erdos_147.variants.janzer_conjecture.R1.H3.R1.H1`

Transfers dyadic-margin integer-constant witnesses to arbitrary `0 < ε ≤ 2 / (r * (r + 1))`
via monotonicity of `|V| ^ e` in the exponent `e` for `[Nonempty V]`.
-/

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R1_H3_R1.H1 := by
  intro hdyad r hr hodd ε hε _hε_le
  set m : ℕ := ⌈ε⁻¹⌉₊
  have hinv_le : (1 : ℝ) / (2 : ℝ) ^ (m + 1) ≤ ε := by
    have h1 : ε⁻¹ ≤ (m : ℝ) := Nat.le_ceil ε⁻¹
    have h2 : (m : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast (Nat.le_succ m).trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := m + 1)))
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    rw [div_le_iff₀ h2pos]
    have h := mul_le_mul_of_nonneg_left (h1.trans h2) hε.le
    rw [mul_inv_cancel₀ hε.ne'] at h
    linarith
  obtain ⟨q, H, M, _heven, hq_ge, hreg, hforce⟩ := hdyad r m hr hodd
  refine ⟨q, H, (M : ℝ), by omega, hreg, Nat.cast_nonneg M, fun V _ _ G hbip hdeg => ?_⟩
  apply hforce V G hbip
  intro v
  have hcard1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hpow_le :
      (Fintype.card V : ℝ) ^ (1 - 2 / (r : ℝ) + 1 / (2 : ℝ) ^ (m + 1)) ≤
        (Fintype.card V : ℝ) ^ (1 - 2 / (r : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hcard1 (by linarith)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg M)) (hdeg v)

import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H1_R1

/-!
# Proof of `Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H1.R1.H1`

Transfers pure-`ℕ` dyadic inequalities `9 * 2 ^ m * |G| ≤ (5 * 2 ^ m + 1) * C(n, 3)` to the
real `(5 / 9 + ε) * C(n, 3)` density bound.
-/

theorem OMA.solution :
    OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro hdyad ε hε
  set m : ℕ := ⌈ε⁻¹⌉₊
  have hinv_le : (1 : ℝ) / (9 * (2 : ℝ) ^ m) ≤ ε := by
    have h1 : ε⁻¹ ≤ (m : ℝ) := Nat.le_ceil ε⁻¹
    have h2 : (m : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := m))
    have h3 : (2 : ℝ) ^ m ≤ 9 * (2 : ℝ) ^ m := by linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
    have hden : (0 : ℝ) < 9 * (2 : ℝ) ^ m := by positivity
    rw [div_le_iff₀ hden]
    have h := mul_le_mul_of_nonneg_left ((h1.trans h2).trans h3) hε.le
    rw [mul_inv_cancel₀ hε.ne'] at h
    linarith
  obtain ⟨N, hN⟩ := hdyad m
  rw [Filter.eventually_atTop]
  refine ⟨max N 4, fun n hn G hG hnoK4 hno1 => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left N 4) hn
  have hn4 : 4 ≤ n := le_trans (le_max_right N 4) hn
  have hnat : 9 * 2 ^ m * G.card ≤ (5 * 2 ^ m + 1) * n.choose 3 := hN n hnN hn4 G hG hnoK4 hno1
  have hreal : (9 * (2 : ℝ) ^ m) * (G.card : ℝ) ≤
      (5 * (2 : ℝ) ^ m + 1) * (n.choose 3 : ℝ) := by
    exact_mod_cast hnat
  have hden : (0 : ℝ) < 9 * (2 : ℝ) ^ m := by positivity
  have hdiv : (G.card : ℝ) ≤
      ((5 : ℝ) / 9 + 1 / (9 * (2 : ℝ) ^ m)) * (n.choose 3 : ℝ) := by
    have hrew : ((5 : ℝ) / 9 + 1 / (9 * (2 : ℝ) ^ m)) * (9 * (2 : ℝ) ^ m) =
        5 * (2 : ℝ) ^ m + 1 := by
      field_simp [hden.ne']
    have hmul : (G.card : ℝ) * (9 * (2 : ℝ) ^ m) ≤
        ((5 : ℝ) / 9 + 1 / (9 * (2 : ℝ) ^ m)) * (n.choose 3 : ℝ) * (9 * (2 : ℝ) ^ m) := by
      calc
        (G.card : ℝ) * (9 * (2 : ℝ) ^ m) = (9 * (2 : ℝ) ^ m) * (G.card : ℝ) := by ring
        _ ≤ (5 * (2 : ℝ) ^ m + 1) * (n.choose 3 : ℝ) := hreal
        _ = ((5 : ℝ) / 9 + 1 / (9 * (2 : ℝ) ^ m)) * (n.choose 3 : ℝ) * (9 * (2 : ℝ) ^ m) := by
          rw [← hrew]; ring
    exact le_of_mul_le_mul_right hmul hden
  have hmono : (5 : ℝ) / 9 + 1 / (9 * (2 : ℝ) ^ m) ≤ 5 / 9 + ε := by linarith
  exact hdiv.trans (mul_le_mul_of_nonneg_right hmono (Nat.cast_nonneg _))

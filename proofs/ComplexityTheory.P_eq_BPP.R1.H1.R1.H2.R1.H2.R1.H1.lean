import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1

/-!
Proof of `ComplexityTheory.P_eq_BPP.R1.H1.R1.H2.R1.H2.R1.H1`.

1. **Integer discrepancy equivalence**: clearing positive denominators `6 * b * d` in `ℚ` converts
   `-(1 / 6) < a / b - c / d < 1 / 6` equivalently to `6 * a * d < 6 * c * b + b * d` and
   `6 * c * b < 6 * a * d + b * d`, which transfer directly to `ℕ` via `exact_mod_cast`.
2. **Quadratic polynomial lower bound**: since `2 ≤ p.natDegree`, `p ≠ 0`, so `1 ≤ p.leadingCoeff`,
   and the single term `p.leadingCoeff * n ^ p.natDegree` in `p.eval n` already satisfies
   `n ^ 2 ≤ n ^ p.natDegree ≤ p.leadingCoeff * n ^ p.natDegree ≤ p.eval n` for `1 ≤ n`.
-/

namespace OMA.P_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1_H1

private lemma rat_discrepancy_iff (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) :
    |(a : ℚ) / (b : ℚ) - (c : ℚ) / (d : ℚ)| < (1 : ℚ) / 6 ↔
      (6 * a * d < 6 * c * b + b * d ∧ 6 * c * b < 6 * a * d + b * d) := by
  have hb' : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have hd' : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hden : (0 : ℚ) < 6 * (b : ℚ) * (d : ℚ) := by positivity
  rw [abs_lt]
  constructor
  · rintro ⟨hlo, hhi⟩
    have h1 : (6 : ℚ) * a * d < 6 * c * b + b * d := by
      have := mul_lt_mul_of_pos_right hhi hden
      have hl : ((a : ℚ) / b - (c : ℚ) / d) * (6 * b * d) = 6 * a * d - 6 * c * b := by
        field_simp
      have hr : ((1 : ℚ) / 6) * (6 * b * d) = b * d := by field_simp
      linarith
    have h2 : (6 : ℚ) * c * b < 6 * a * d + b * d := by
      have := mul_lt_mul_of_pos_right hlo hden
      have hl : (-(1 : ℚ) / 6) * (6 * b * d) = -(b * d) := by field_simp
      have hr : ((a : ℚ) / b - (c : ℚ) / d) * (6 * b * d) = 6 * a * d - 6 * c * b := by
        field_simp
      linarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    have h1q : (6 : ℚ) * a * d < 6 * c * b + b * d := by exact_mod_cast h1
    have h2q : (6 : ℚ) * c * b < 6 * a * d + b * d := by exact_mod_cast h2
    constructor
    · rw [lt_sub_iff_add_lt]
      have hmul : (-( (1 : ℚ) / 6) + (c : ℚ) / d) * (6 * b * d) < ((a : ℚ) / b) * (6 * b * d) := by
        have hl : (-( (1 : ℚ) / 6) + (c : ℚ) / d) * (6 * b * d) = 6 * c * b - b * d := by
          field_simp; ring
        have hr : ((a : ℚ) / b) * (6 * b * d) = 6 * a * d := by field_simp
        linarith
      exact (mul_lt_mul_iff_left₀ hden).mp hmul
    · have hmul : ((a : ℚ) / b - (c : ℚ) / d) * (6 * b * d) < ((1 : ℚ) / 6) * (6 * b * d) := by
        have hl : ((a : ℚ) / b - (c : ℚ) / d) * (6 * b * d) = 6 * a * d - 6 * c * b := by
          field_simp
        have hr : ((1 : ℚ) / 6) * (6 * b * d) = b * d := by field_simp
        linarith
      exact (mul_lt_mul_iff_left₀ hden).mp hmul

private lemma quad_eval_le (p : Polynomial ℕ) (hdeg : 2 ≤ p.natDegree) (n : ℕ) (hn : 1 ≤ n) :
    n ^ 2 ≤ p.eval n := by
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdeg
    omega
  have hlc : 1 ≤ p.leadingCoeff := Nat.pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0)
  have hmem : p.natDegree ∈ p.support :=
    Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp0)
  have hterm : p.coeff p.natDegree * n ^ p.natDegree ≤ p.eval n := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    exact Finset.single_le_sum (f := fun i => p.coeff i * n ^ i) (fun _ _ => Nat.zero_le _) hmem
  calc n ^ 2
      ≤ n ^ p.natDegree := Nat.pow_le_pow_right hn hdeg
    _ = 1 * n ^ p.natDegree := (one_mul _).symm
    _ ≤ p.leadingCoeff * n ^ p.natDegree := Nat.mul_le_mul_right _ hlc
    _ = p.coeff p.natDegree * n ^ p.natDegree := rfl
    _ ≤ p.eval n := hterm

end OMA.P_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1.H1 :=
  ⟨OMA.P_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1_H1.rat_discrepancy_iff,
   OMA.P_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1_H1.quad_eval_le⟩

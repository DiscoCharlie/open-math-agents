import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro p hp n
    cases n with
    | zero => simp
    | succ m =>
      have hp0 : p ≠ 0 := by
        intro h0; subst h0; simp at hp
      have hlc : 1 ≤ p.leadingCoeff := Nat.one_le_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp0)
      have hmem : p.natDegree ∈ p.support := Polynomial.natDegree_mem_support_of_nonzero hp0
      have hterm : p.coeff p.natDegree * (m + 1) ^ p.natDegree ≤ p.eval (m + 1) := by
        rw [Polynomial.eval_eq_sum]
        exact Finset.single_le_sum (f := fun i => p.coeff i * (m + 1) ^ i)
          (fun _ _ => Nat.zero_le _) hmem
      have hpow : (m + 1) ^ 2 ≤ (m + 1) ^ p.natDegree :=
        Nat.pow_le_pow_right (Nat.succ_pos m) hp
      calc (m + 1) ^ 2 ≤ (m + 1) ^ p.natDegree := hpow
        _ = 1 * (m + 1) ^ p.natDegree := (one_mul _).symm
        _ ≤ p.leadingCoeff * (m + 1) ^ p.natDegree := Nat.mul_le_mul_right _ hlc
        _ = p.coeff p.natDegree * (m + 1) ^ p.natDegree := rfl
        _ ≤ p.eval (m + 1) := hterm
  · intro a b q d hq hint
    have hq_pos : (0 : ℚ) < (q : ℚ) := by positivity
    have h2_pos : (0 : ℚ) < (2 : ℚ) ^ d := by positivity
    have hden_pos : (0 : ℚ) < (q : ℚ) * (2 : ℚ) ^ d := mul_pos hq_pos h2_pos
    have hdiff : (a : ℚ) / (q : ℚ) - (b : ℚ) / (2 : ℚ) ^ d =
        ((a : ℚ) * (2 : ℚ) ^ d - (b : ℚ) * (q : ℚ)) / ((q : ℚ) * (2 : ℚ) ^ d) := by
      field_simp
    rw [hdiff, abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
    have hint_q : (6 : ℚ) * |(a : ℚ) * (2 : ℚ) ^ d - (b : ℚ) * (q : ℚ)| <
        (q : ℚ) * (2 : ℚ) ^ d := by
      exact_mod_cast hint
    linarith

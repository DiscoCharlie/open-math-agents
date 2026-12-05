import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H1_R1

/-!
# Proof of `ComplexityTheory.P_eq_BPP.R1.H1.R1.H2.R1.H1.R1.H1`

Proves `p.eval n = p.coeff 1 * n + p.coeff 0` (`1 ≤ p.coeff 1`) for `p.natDegree = 1` and
transfers pure-`ℕ` cross-multiplied discrepancy bounds to `|A / Q - B / 2 ^ L| < 1 / 6` in `ℚ`.
-/

private lemma eval_eq_linear_of_natDegree_one {p : Polynomial ℕ} (hp : p.natDegree = 1) (n : ℕ) :
    p.eval n = p.coeff 1 * n + p.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range, hp, Finset.sum_range_succ, Finset.sum_range_one]
  ring

private lemma rat_abs_div_sub_lt_sixth {A B Q T : ℕ} (hQ : 0 < Q) (hT : 0 < T)
    (h1 : 6 * (A * T) < 6 * (B * Q) + Q * T) (h2 : 6 * (B * Q) < 6 * (A * T) + Q * T) :
    |(A : ℚ) / (Q : ℚ) - (B : ℚ) / (T : ℚ)| < (1 : ℚ) / 6 := by
  have hQpos : (0 : ℚ) < (Q : ℚ) := by exact_mod_cast hQ
  have hTpos : (0 : ℚ) < (T : ℚ) := by exact_mod_cast hT
  have hQT : (0 : ℚ) < (Q : ℚ) * (T : ℚ) := mul_pos hQpos hTpos
  have h1q : 6 * ((A : ℚ) * (T : ℚ)) < 6 * ((B : ℚ) * (Q : ℚ)) + (Q : ℚ) * (T : ℚ) := by
    exact_mod_cast h1
  have h2q : 6 * ((B : ℚ) * (Q : ℚ)) < 6 * ((A : ℚ) * (T : ℚ)) + (Q : ℚ) * (T : ℚ) := by
    exact_mod_cast h2
  rw [abs_lt]
  constructor
  · have hmul : -((Q : ℚ) * (T : ℚ)) < 6 * ((A : ℚ) * (T : ℚ) - (B : ℚ) * (Q : ℚ)) := by linarith
    have hdiv : -(1 : ℚ) / 6 < ((A : ℚ) * (T : ℚ) - (B : ℚ) * (Q : ℚ)) / ((Q : ℚ) * (T : ℚ)) := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 6) hQT]
      linarith
    have heq : (A : ℚ) / (Q : ℚ) - (B : ℚ) / (T : ℚ) =
        ((A : ℚ) * (T : ℚ) - (B : ℚ) * (Q : ℚ)) / ((Q : ℚ) * (T : ℚ)) := by
      field_simp [hQpos.ne', hTpos.ne']
    rw [heq]; linarith
  · have hmul : 6 * ((A : ℚ) * (T : ℚ) - (B : ℚ) * (Q : ℚ)) < (Q : ℚ) * (T : ℚ) := by linarith
    have hdiv : ((A : ℚ) * (T : ℚ) - (B : ℚ) * (Q : ℚ)) / ((Q : ℚ) * (T : ℚ)) < (1 : ℚ) / 6 := by
      rw [div_lt_div_iff₀ hQT (by norm_num : (0 : ℚ) < 6)]
      linarith
    have heq : (A : ℚ) / (Q : ℚ) - (B : ℚ) / (T : ℚ) =
        ((A : ℚ) * (T : ℚ) - (B : ℚ) * (Q : ℚ)) / ((Q : ℚ) * (T : ℚ)) := by
      field_simp [hQpos.ne', hTpos.ne']
    rw [heq]; exact hdiv

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro hcore p R hdeg hR
  have ha_ne : p.coeff 1 ≠ 0 := by
    have hne : p ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    rw [← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hne
  have ha_ge : 1 ≤ p.coeff 1 := Nat.pos_of_ne_zero ha_ne
  obtain ⟨q, G, hG, hspec⟩ := hcore (p.coeff 1) (p.coeff 0) R ha_ge hR
  refine ⟨q, G, hG, fun x => ?_⟩
  have heval : p.eval x.length = p.coeff 1 * x.length + p.coeff 0 :=
    eval_eq_linear_of_natDegree_one hdeg x.length
  obtain ⟨hQ, hlen, h1, h2⟩ := hspec x
  refine ⟨hQ, ?_, ?_⟩
  · simpa [heval] using hlen
  · have hcast : (2 : ℚ) ^ (p.coeff 1 * x.length + p.coeff 0) =
        ((2 ^ (p.coeff 1 * x.length + p.coeff 0) : ℕ) : ℚ) := by norm_cast
    rw [heval, hcast]
    exact rat_abs_div_sub_lt_sixth hQ (Nat.pow_pos (by norm_num)) h1 h2

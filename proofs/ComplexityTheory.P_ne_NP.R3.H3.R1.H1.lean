import OMAReductions.R_ComplexityTheory_P_ne_NP_R3_H3_R1

/-!
# Proof of `ComplexityTheory.P_ne_NP.R3.H3.R1.H1`

Proves `m ^ 2 < 2 ^ m` for all `m ≥ 5` by induction, deducing `10 * (q * m) < 2 ^ m`
whenever `10 * q + 5 ≤ m`.
-/

private lemma sq_lt_two_pow {m : ℕ} (hm : 5 ≤ m) : m ^ 2 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2k : 2 * k + 1 < k ^ 2 := by nlinarith
    calc
      (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      _ < k ^ 2 + k ^ 2 := Nat.add_lt_add_left h2k _
      _ = 2 * k ^ 2 := by ring
      _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ = 2 ^ (k + 1) := by rw [pow_succ']

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R3_H3_R1.H1 := by
  intro q m hm
  have h10q : 10 * q ≤ m := by omega
  have hmul : 10 * (q * m) ≤ m ^ 2 := by
    calc
      10 * (q * m) = (10 * q) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m h10q
      _ = m ^ 2 := (sq m).symm
  exact lt_of_le_of_lt hmul (sq_lt_two_pow (by omega))

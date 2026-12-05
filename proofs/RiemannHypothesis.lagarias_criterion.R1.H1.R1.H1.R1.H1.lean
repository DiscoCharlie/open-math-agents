import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1

open Real
open scoped ArithmeticFunction.sigma

private lemma sum_pow_lt_two_mul_pow (p : ℕ) (hp : 2 ≤ p) :
    ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), p ^ i < 2 * p ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ]
    have ih := sum_pow_lt_two_mul_pow p hp k
    have hmul : 2 * p ^ k ≤ p * p ^ k := Nat.mul_le_mul_right (p ^ k) hp
    have hpow : p * p ^ k = p ^ (k + 1) := (pow_succ' p k).symm
    omega

theorem OMA.solution :
    OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1.H1 := by
  intro n hn hpp
  rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hp, hk, rfl⟩
  have hsig : σ 1 (p ^ k) < 2 * p ^ k := by
    rw [ArithmeticFunction.sigma_apply_prime_pow hp]
    simpa [pow_one] using sum_pow_lt_two_mul_pow p hp.two_le k
  have hsigR : (σ 1 (p ^ k) : ℝ) < 2 * ((p ^ k : ℕ) : ℝ) := by exact_mod_cast hsig
  have hexp1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp1_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h8 : Real.exp 8 < ((p ^ k : ℕ) : ℝ) := by
    have h1 : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h2 : (Real.exp 1) ^ 8 < (2.72 : ℝ) ^ 8 := pow_lt_pow_left₀ hexp1 hexp1_pos.le (by norm_num)
    have h3 : (2.72 : ℝ) ^ 8 < 5040 := by norm_num
    have h4 : (5040 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_gt8 : (8 : ℝ) < Real.log ((p ^ k : ℕ) : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0 < p ^ k))]
    exact h8
  have h2 : Real.exp 2 < Real.log ((p ^ k : ℕ) : ℝ) := by
    have h1 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h2' : (Real.exp 1) ^ 2 < (2.72 : ℝ) ^ 2 := pow_lt_pow_left₀ hexp1 hexp1_pos.le (by norm_num)
    have h3 : (2.72 : ℝ) ^ 2 < 8 := by norm_num
    linarith
  have hloglog : (2 : ℝ) < Real.log (Real.log ((p ^ k : ℕ) : ℝ)) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact h2
  have hgamma : (1 : ℝ) < Real.exp eulerMascheroniConstant :=
    Real.one_lt_exp_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  have hn_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p ^ k)
  have hmul1 : ((p ^ k : ℕ) : ℝ) < Real.exp eulerMascheroniConstant * ((p ^ k : ℕ) : ℝ) := by
    nlinarith
  have hmul2 : 2 * ((p ^ k : ℕ) : ℝ) <
      Real.exp eulerMascheroniConstant * ((p ^ k : ℕ) : ℝ) * Real.log (Real.log ((p ^ k : ℕ) : ℝ)) := by
    nlinarith
  exact lt_trans hsigR hmul2

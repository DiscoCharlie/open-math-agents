import OMAStatements.S_oeis_a084950
import Mathlib

namespace OMA.P_a084950
open Polynomial Filter Topology OMA.S_oeis_a084950

lemma T_cast (m r : ℕ) : ((T (2 * m + r) m : ℕ) : ℚ) = ((m + r).factorial : ℚ) ^ 2 / ((m.factorial : ℚ) ^ 2 * r.factorial) := by
  have hm : (m.factorial : ℚ) ≠ 0 := by positivity
  unfold T; rw [if_pos (by omega), show 2 * m + r - m = m + r by omega, Nat.cast_mul,
    Nat.cast_div (Nat.factorial_dvd_factorial (by omega)) hm, Nat.cast_choose ℚ (by omega : m ≤ m + r), Nat.add_sub_cancel_left]
  field_simp

lemma T_rec (n m : ℕ) : T (n + 2) (m + 1) = (n + 2) * T (n + 1) (m + 1) + T n m := by
  rcases lt_trichotomy (2 * (m + 1)) (n + 2) with h | h | h
  · obtain ⟨r, hr⟩ : ∃ r, n + 2 = 2 * (m + 1) + (r + 1) := ⟨n + 2 - 2 * (m + 1) - 1, by omega⟩
    have key : ((T (n + 2) (m + 1) : ℕ) : ℚ) = (((n + 2) * T (n + 1) (m + 1) + T n m : ℕ) : ℚ) := by
      push_cast
      rw [show n + 2 = 2 * (m + 1) + (r + 1) from hr, show n + 1 = 2 * (m + 1) + r by omega, show n = 2 * m + (r + 1) by omega,
        T_cast, T_cast, T_cast]
      have f1 : m + 1 + (r + 1) = (m + r + 1) + 1 := by omega
      have f2 : m + 1 + r = m + r + 1 := by omega
      have f3 : m + (r + 1) = m + r + 1 := by omega
      rw [f1, f2, f3]; simp only [Nat.factorial_succ]; push_cast
      have : (m.factorial : ℚ) ≠ 0 := by positivity
      have : (r.factorial : ℚ) ≠ 0 := by positivity
      have : (m : ℚ) + 1 ≠ 0 := by positivity
      have : (r : ℚ) + 1 ≠ 0 := by positivity
      field_simp; ring
    exact_mod_cast key
  · have hnm : n = 2 * m := (by omega); subst hnm
    have a1 : T (2 * m + 2) (m + 1) = 1 := by
      have := T_cast (m + 1) 0; simp only [add_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at this
      rw [div_self (by positivity), show 2 * (m + 1) = 2 * m + 2 by omega] at this; exact_mod_cast this
    have a3 : T (2 * m) m = 1 := by
      have := T_cast m 0; simp only [add_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at this
      rw [div_self (by positivity)] at this; exact_mod_cast this
    rw [a1, a3, show T (2 * m + 1) (m + 1) = 0 by unfold T; rw [if_neg (by omega)]]; simp
  · rw [show T (n + 2) (m + 1) = 0 by unfold T; rw [if_neg (by omega)],
        show T (n + 1) (m + 1) = 0 by unfold T; rw [if_neg (by omega)],
        show T n m = 0 by unfold T; rw [if_neg (by omega)]]; simp

lemma Q_coeff_aux (n : ℕ) : (∀ m, (Q n).coeff m = (T n m : ℤ)) ∧ (∀ m, (Q (n + 1)).coeff m = (T (n + 1) m : ℤ)) := by
  induction n with
  | zero =>
    refine ⟨fun m => ?_, fun m => ?_⟩
    · change (B 1).coeff m = _; rw [B, coeff_one]
      rcases m with _ | m; · simp [T]
      · simp [show T 0 (m + 1) = 0 by unfold T; rw [if_neg (by omega)]]
    · change (B 2).coeff m = _; rw [B, B, B]
      rcases m with _ | m; · simp [T]
      · simp [show T 1 (m + 1) = 0 by unfold T; rw [if_neg (by omega)], coeff_one]
  | succ n ih =>
    refine ⟨ih.2, fun m => ?_⟩
    change (B (n + 3)).coeff m = _; rw [B]
    have h1 : ∀ k, (B (n + 2)).coeff k = (T (n + 1) k : ℤ) := ih.2
    have h0 : ∀ k, (B (n + 1)).coeff k = (T n k : ℤ) := ih.1
    rcases m with _ | m
    · rw [coeff_add, coeff_C_mul, mul_coeff_zero, coeff_X_zero, zero_mul, add_zero, h1, show T (n + 1) 0 = (n + 1).factorial by simp [T],
        show T (n + 2) 0 = (n + 2).factorial by simp [T], Nat.factorial_succ (n + 1)]; push_cast; ring
    · rw [coeff_add, coeff_C_mul, coeff_X_mul, h1, h0, T_rec]; push_cast; ring

lemma Q_eq (n : ℕ) : Q n = ∑ m ∈ Finset.range (n / 2 + 1), C (T n m : ℤ) * X ^ m := by
  ext m; rw [(Q_coeff_aux n).1, finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (n / 2 + 1)) m (fun j => (T n j : ℤ))]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range] at h; rw [show T n m = 0 by unfold T; rw [if_neg (by omega)]]; rfl

lemma Q_five : Q 5 = 120 + 96 * X + 9 * X ^ 2 := by
  rw [Q_eq]; simp [Finset.sum_range_succ, show T 5 0 = 120 by decide, show T 5 1 = 96 by decide, show T 5 2 = 9 by decide]

noncomputable def av (k : ℕ) : ℤ := (A k).eval 1
noncomputable def bv (k : ℕ) : ℤ := (B k).eval 1
lemma av_rec (k : ℕ) : av (k + 2) = (k + 1) * av (k + 1) + av k := by simp [av, A]
lemma bv_rec (k : ℕ) : bv (k + 2) = (k + 1) * bv (k + 1) + bv k := by simp [bv, B]

lemma bv_bounds (k : ℕ) : 0 ≤ bv k ∧ (k : ℤ) ≤ bv (k + 1) ∧ 1 ≤ bv (k + 1) := by
  induction k with
  | zero => simp [bv, B]
  | succ k ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨by linarith, by rw [bv_rec]; push_cast; nlinarith, by rw [bv_rec]; nlinarith⟩

noncomputable def t (v j : ℕ) : ℝ := 1 / ((j.factorial : ℝ) * ((j + v).factorial : ℝ))
lemma t_pos (v j : ℕ) : 0 < t v j := by unfold t; positivity
lemma t_sum (v : ℕ) : Summable (t v) := by
  have h := Real.summable_pow_div_factorial 1; simp only [one_pow] at h
  exact Summable.of_nonneg_of_le (fun j => (t_pos v j).le) (fun j => by
    unfold t; apply one_div_le_one_div_of_le (by positivity)
    have : (1 : ℝ) ≤ ((j + v).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    nlinarith [show (0 : ℝ) < j.factorial by positivity]) h
lemma f_pos (v : ℕ) : 0 < besselI2 v := (t_sum v).tsum_pos (fun j => (t_pos v j).le) 0 (t_pos v 0)
lemma f_le (v : ℕ) : besselI2 v ≤ besselI2 0 :=
  (t_sum v).tsum_le_tsum (fun j => one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le (by omega)) (by positivity))) (t_sum 0)

lemma f_rec (v : ℕ) : besselI2 v = (v + 1) * besselI2 (v + 1) + besselI2 (v + 2) := by
  set g : ℕ → ℝ := fun j => (j : ℝ) / ((j.factorial : ℝ) * ((j + v + 1).factorial : ℝ))
  have h1 (j : ℕ) : t v j = (v + 1) * t (v + 1) j + g j := by
    simp only [t, g]; rw [← add_assoc, Nat.factorial_succ (j + v)]; push_cast
    have : (j.factorial : ℝ) ≠ 0 := by positivity
    have : ((j + v).factorial : ℝ) ≠ 0 := by positivity
    have : (j : ℝ) + v + 1 ≠ 0 := by positivity
    field_simp; ring
  have hgs : Summable g := by
    rw [show g = fun j => t v j - (v + 1) * t (v + 1) j from funext fun j => by rw [h1 j]; ring]
    exact (t_sum v).sub ((t_sum (v + 1)).mul_left _)
  have h3 : ∑' j, g j = besselI2 (v + 2) := by
    rw [hgs.tsum_eq_zero_add]; simp only [g, Nat.cast_zero, zero_div, zero_add]
    change ∑' j, _ = ∑' j, t (v + 2) j
    exact tsum_congr fun j => by
      dsimp only [t]; rw [show j + 1 + v + 1 = j + (v + 2) by omega, Nat.factorial_succ j]; push_cast
      have : (j.factorial : ℝ) ≠ 0 := by positivity
      have : ((j + (v + 2)).factorial : ℝ) ≠ 0 := by positivity
      have : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp
  rw [← h3, show besselI2 v = ∑' j, t v j from rfl, show besselI2 (v + 1) = ∑' j, t (v + 1) j from rfl,
    ← tsum_mul_left, ← ((t_sum (v + 1)).mul_left _).tsum_add hgs]
  exact tsum_congr h1

lemma err (k : ℕ) : (besselI2 1 * bv k - besselI2 0 * av k = (-1) ^ (k + 1) * besselI2 k) ∧
    (besselI2 1 * bv (k + 1) - besselI2 0 * av (k + 1) = (-1) ^ (k + 2) * besselI2 (k + 1)) := by
  induction k with
  | zero => simp [av, bv, A, B]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩; rw [bv_rec, av_rec]; push_cast
    have hr := f_rec k; obtain ⟨i1, i2⟩ := ih
    rw [show (-1 : ℝ) ^ (k + 1 + 2) = (-1) ^ (k + 1) by ring]
    rw [show (-1 : ℝ) ^ (k + 2) = -(-1) ^ (k + 1) by ring] at i2
    rw [show besselI2 (k + 2) = besselI2 k - (k + 1) * besselI2 (k + 1) by linarith]
    linear_combination ((k : ℝ) + 1) * i2 + i1

lemma diff_eq (n : ℕ) : besselI2 1 / besselI2 0 - (av (n + 1) : ℝ) / (bv (n + 1) : ℝ) =
    (-1) ^ n * (besselI2 (n + 1) / (besselI2 0 * (bv (n + 1) : ℝ))) := by
  have h0 := f_pos 0; have hb : (0 : ℝ) < bv (n + 1) := by exact_mod_cast (bv_bounds n).2.2
  have e := (err n).2; rw [show (-1 : ℝ) ^ (n + 2) = (-1) ^ n by ring] at e
  field_simp; linear_combination e

lemma tendsto_conv : Tendsto (fun n : ℕ => (((P n).eval 1 : ℤ) : ℝ) / (((Q n).eval 1 : ℤ) : ℝ)) atTop (𝓝 (besselI2 1 / besselI2 0)) := by
  have habs (n : ℕ) (hn : 1 ≤ n) : |besselI2 1 / besselI2 0 - (av (n + 1) : ℝ) / bv (n + 1)| ≤ 1 / (n : ℝ) := by
    have h0 := f_pos 0; have hbn : (n : ℝ) ≤ bv (n + 1) := by exact_mod_cast (bv_bounds n).2.1
    have hb1 : (1 : ℝ) ≤ bv (n + 1) := by exact_mod_cast (bv_bounds n).2.2
    rw [diff_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (div_pos (f_pos _) (by positivity)), div_le_div_iff₀ (by positivity) (by exact_mod_cast hn)]
    nlinarith [f_le (n + 1), f_pos (n + 1)]
  have hlim : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := besselI2 1 / besselI2 0)).sub hlim)
    (by simpa only [add_zero] using (tendsto_const_nhds (x := besselI2 1 / besselI2 0)).add hlim) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have := abs_le.1 (habs n hn); show _ ≤ (av (n + 1) : ℝ) / bv (n + 1); linarith [this.2]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have := abs_le.1 (habs n hn); show (av (n + 1) : ℝ) / bv (n + 1) ≤ _; linarith [this.1]

def pr : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((1, 0), (0, 1))
  | k + 1 => let s := pr k; ((s.1.2, (k + 1) * s.1.2 + s.1.1), (s.2.2, (k + 1) * s.2.2 + s.2.1))

lemma pr_eq (k : ℕ) : pr k = ((av k, av (k + 1)), (bv k, bv (k + 1))) := by
  induction k with
  | zero => simp [pr, av, bv, A, B]
  | succ k ih => rw [pr, ih, av_rec, bv_rec]

lemma dec_bds : (0.697774657964 : ℝ) < besselI2 1 / besselI2 0 ∧ besselI2 1 / besselI2 0 < 0.697774657965 := by
  have hv : ((av 11, av 12), (bv 11, bv 12)) = ((5225670, 57999271), (7489051, 83120346)) := by
    rw [← pr_eq 11]; decide +kernel
  simp only [Prod.mk.injEq] at hv
  have h10 := diff_eq 10; have h11 := diff_eq 11
  have hp10 : 0 < besselI2 11 / (besselI2 0 * (bv 11 : ℝ)) :=
    div_pos (f_pos _) (mul_pos (f_pos 0) (by exact_mod_cast (bv_bounds 10).2.2))
  have hp11 : 0 < besselI2 12 / (besselI2 0 * (bv 12 : ℝ)) :=
    div_pos (f_pos _) (mul_pos (f_pos 0) (by exact_mod_cast (bv_bounds 11).2.2))
  rw [show (-1 : ℝ) ^ 10 = 1 by norm_num, one_mul] at h10
  rw [show (-1 : ℝ) ^ 11 = -1 by norm_num] at h11
  have hlo : (av 11 : ℝ) / bv 11 < besselI2 1 / besselI2 0 := by linarith
  have hhi : besselI2 1 / besselI2 0 < (av 12 : ℝ) / bv 12 := by linarith
  rw [hv.1.1, hv.2.1] at hlo; rw [hv.1.2, hv.2.2] at hhi
  exact ⟨lt_trans (by norm_num) hlo, lt_trans hhi (by norm_num)⟩

end OMA.P_a084950

theorem OMA.solution : type_of% @OMA.S_oeis_a084950.main :=
  ⟨OMA.P_a084950.Q_eq, OMA.P_a084950.tendsto_conv, OMA.P_a084950.dec_bds, OMA.P_a084950.Q_five⟩

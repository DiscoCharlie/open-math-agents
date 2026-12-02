import OMAStatements.S_oeis_a285962

namespace OMA.P_a285962
open OMA.S_oeis_a285962 Filter Topology

lemma tm_ev (m : ℕ) : tm (2 * m) = tm m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  · unfold tm; rw [Nat.digits_def' (by norm_num) (by omega)]; simp

lemma tm_od (m : ℕ) : tm (2 * m + 1) = 1 - tm m := by
  unfold tm; rw [Nat.digits_def' (by norm_num) (by omega), show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega, List.count_cons_self]; omega

lemma tm_le (n : ℕ) : tm n ≤ 1 := by unfold tm; omega

def ch (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, if tm j ≠ tm (j + 1) then 1 else 0
def c01 (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, if tm j = 0 ∧ tm (j + 1) = 1 then 1 else 0
def zc (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, if tm j = 0 then 1 else 0
noncomputable def Z (k : ℕ) : ℕ := Nat.count (fun j => w j = 0) k
noncomputable def O (k : ℕ) : ℕ := Nat.count (fun j => w j = 1) k

lemma ch_s (n : ℕ) : ch (n + 1) = ch n + if tm n ≠ tm (n + 1) then 1 else 0 := Finset.sum_range_succ _ _
lemma c01_s (n : ℕ) : c01 (n + 1) = c01 n + if tm n = 0 ∧ tm (n + 1) = 1 then 1 else 0 := Finset.sum_range_succ _ _
lemma zc_s (n : ℕ) : zc (n + 1) = zc n + if tm n = 0 then 1 else 0 := Finset.sum_range_succ _ _

lemma ch_two (m : ℕ) : (ch (2 * m) : ℤ) = 2 * m - ch m := by
  induction m with
  | zero => simp [ch]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, ch_s, ch_s, ch_s m, tm_ev, tm_od, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, tm_ev]
    have := tm_le m; have := tm_le (m + 1); push_cast; split_ifs <;> omega

lemma E_bnd (n : ℕ) : |3 * (ch n : ℤ) - 2 * n| ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp [ch, tm]
    · obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
      · have hlog : Nat.log 2 (2 * m) = Nat.log 2 m + 1 := by rw [Nat.log_of_one_lt_of_le (by norm_num) h]; simp
        rw [ch_two, hlog, show 3 * (2 * (m : ℤ) - ch m) - 2 * ↑(2 * m) = -(3 * (ch m : ℤ) - 2 * m) by push_cast; ring, abs_neg]
        have := ih m (by omega); push_cast; linarith
      · have hlog : Nat.log 2 (2 * m + 1) = Nat.log 2 m + 1 := by rw [Nat.log_of_one_lt_of_le (by norm_num) h, show (2 * m + 1) / 2 = m by omega]
        have hch : (ch (2 * m + 1) : ℤ) = 2 * m + 1 - ch m := by
          rw [ch_s, tm_ev, tm_od]; have := tm_le m; push_cast; rw [ch_two]; split_ifs <;> omega
        rw [hch, hlog, show 3 * (2 * (m : ℤ) + 1 - ch m) - 2 * ↑(2 * m + 1) = 1 - (3 * (ch m : ℤ) - 2 * m) by push_cast; ring]
        have := ih m (by omega); have := abs_sub (1 : ℤ) (3 * (ch m : ℤ) - 2 * m); norm_num at this; push_cast; linarith

lemma O_bnd (k : ℕ) : |8 * (O k : ℤ) - 6 * k| ≤ Nat.log 2 (2 * k + 1) + 8 ∧ 5 * k ≤ 8 * O k + 8 := by
  have h2c (n : ℕ) : 2 * c01 n = ch n + tm n := by
    induction n with | zero => simp [c01, ch, tm] | succ n ih => rw [c01_s, ch_s]; have := tm_le n; have := tm_le (n + 1); split_ifs <;> omega
  have hch_le (n : ℕ) : ch n ≤ n := by
    induction n with | zero => simp [ch] | succ n ih => rw [ch_s]; split_ifs <;> omega
  have hzc2 (m : ℕ) : zc (2 * m) = m := by
    induction m with | zero => simp [zc] | succ m ih => rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, zc_s, zc_s, ih, tm_od, tm_ev]; have := tm_le m; split_ifs <;> omega
  have hzc (p : ℕ) : p ≤ 2 * zc p + 1 ∧ 2 * zc p ≤ p + 1 := by
    obtain ⟨m, rfl | rfl⟩ : ∃ m, p = 2 * m ∨ p = 2 * m + 1 := ⟨p / 2, by omega⟩
    · rw [hzc2]; omega
    · rw [zc_s, hzc2]; split_ifs <;> omega
  have hlog_le : Nat.log 2 (2 * k + 1) ≤ k := by
    have h : 2 * k + 1 < 2 ^ (k + 1) := by induction k with | zero => norm_num | succ k ih => rw [pow_succ]; omega
    have := Nat.log_lt_of_lt_pow (by omega) h; omega
  have hinv (j : ℕ) : j + c01 (pos j) = pos j ∧ Z j + c01 (pos j) = zc (pos j) := by
    induction j with
    | zero => simp [pos, Z, c01, zc]
    | succ j ih =>
      obtain ⟨h1, h2⟩ := ih
      by_cases hm : tm (pos j) = 0 ∧ tm (pos j + 1) = 1
      · have hp : pos (j + 1) = pos j + 2 := if_pos hm
        have hc : c01 (pos j + 2) = c01 (pos j) + 1 := by rw [c01_s, c01_s, if_pos hm, if_neg (by omega)]
        have hz : zc (pos j + 2) = zc (pos j) + 1 := by rw [zc_s, zc_s, if_pos hm.1, if_neg (by omega)]
        rw [hp, hc, hz, Z, Nat.count_succ, show w j = 1 by unfold w; rw [if_pos hm]]; simp only [one_ne_zero, ↓reduceIte, add_zero]
        exact ⟨by omega, by exact (by omega : Z j + (c01 (pos j) + 1) = zc (pos j) + 1)⟩
      · have hp : pos (j + 1) = pos j + 1 := if_neg hm
        have hc : c01 (pos j + 1) = c01 (pos j) := by rw [c01_s, if_neg hm, add_zero]
        rw [hp, hc, zc_s, Z, Nat.count_succ, show w j = tm (pos j) by unfold w; rw [if_neg hm]]
        change j + 1 + c01 (pos j) = pos j + 1 ∧ (Z j + if tm (pos j) = 0 then 1 else 0) + c01 (pos j) = zc (pos j) + if tm (pos j) = 0 then 1 else 0
        split_ifs <;> omega
  have hZO (j : ℕ) : Z j + O j = j := by
    induction j with
    | zero => simp [Z, O]
    | succ j ih =>
      have hw : w j ≤ 1 := by unfold w; split_ifs <;> [exact le_rfl; exact tm_le _]
      rw [Z, O, Nat.count_succ, Nat.count_succ]; change (Z j + _) + (O j + _) = j + 1; split_ifs <;> omega
  obtain ⟨h1, h2⟩ := hinv k
  have := h2c (pos k); have hE := E_bnd (pos k); have := hch_le (pos k); have := tm_le (pos k); have := hzc (pos k)
  have hlog : Nat.log 2 (pos k) ≤ Nat.log 2 (2 * k + 1) := Nat.log_mono_right (by omega); have := hZO k
  rw [abs_le] at hE ⊢; refine ⟨⟨by omega, by omega⟩, by omega⟩

theorem conjecture : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (4 / 3)) := by
  have hinf : (setOf fun k => w k = 1).Infinite := fun hfin => by
    obtain ⟨B, hB⟩ := hfin.bddAbove
    have hc : O (2 * B + 4) ≤ B + 1 := by
      rw [O, Nat.count_eq_card_filter_range, ← Finset.card_range (B + 1)]
      exact Finset.card_le_card fun j hj => Finset.mem_range.2 (Nat.lt_succ_of_le (hB (Finset.mem_filter.1 hj).2))
    have := (O_bnd (2 * B + 4)).2; omega
  have hab {n : ℕ} (hn : 1 ≤ n) : |6 * (a n : ℝ) - 8 * n| ≤ Real.logb 2 (4 * n + 1) + 10 := by
    set k := Nat.nth (fun k => w k = 1) (n - 1)
    have hO : O k = n - 1 := Nat.count_nth_of_infinite hinf (n - 1)
    obtain ⟨h1, h2⟩ := O_bnd k; rw [hO] at h1 h2
    have hlog : (Nat.log 2 (2 * k + 1) : ℝ) ≤ Real.logb 2 (4 * n + 1) :=
      (Real.natLog_le_logb _ _).trans (Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast (show 2 * k + 1 ≤ 4 * n + 1 by omega)))
    rw [abs_le] at h1 ⊢; rw [show ((n - 1 : ℕ) : ℤ) = n - 1 by omega] at h1
    rw [show a n = k + 1 from rfl]
    have h1a : (8 * ((n : ℤ) - 1) - 6 * k : ℝ) ≥ -(Nat.log 2 (2 * k + 1) + 8 : ℝ) := by exact_mod_cast h1.1
    have h1b : (8 * ((n : ℤ) - 1) - 6 * k : ℝ) ≤ (Nat.log 2 (2 * k + 1) + 8 : ℝ) := by exact_mod_cast h1.2
    push_cast at h1a h1b ⊢; constructor <;> linarith
  have htend : Tendsto (fun n : ℕ => (Real.logb 2 (4 * n + 1) + 10) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) :=
      (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0)).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 1
    have hlim : Tendsto (fun n : ℕ => (1 / Real.log 2) * (Real.log (n : ℝ) / n) + (Real.log 5 / Real.log 2 + 10) * (1 / n)) atTop (𝓝 0) := by
      simpa using (h1.const_mul (1 / Real.log 2)).add (h2.const_mul (Real.log 5 / Real.log 2 + 10))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have : (1 : ℝ) ≤ n := (by exact_mod_cast hn)
      have : 0 ≤ Real.logb 2 (4 * n + 1) := Real.logb_nonneg (by norm_num) (by linarith); positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1 : ℝ) ≤ n := (by exact_mod_cast hn); have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h7 : Real.log (4 * n + 1) ≤ Real.log 5 + Real.log n := by rw [← Real.log_mul (by norm_num) (by linarith)]; exact Real.log_le_log (by linarith) (by nlinarith)
      have hdiv : Real.logb 2 (4 * n + 1) ≤ (Real.log 5 + Real.log n) / Real.log 2 := div_le_div_of_nonneg_right h7 hl2.le
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < n), add_mul,
        show (1 / Real.log 2) * (Real.log n / n) * n + (Real.log 5 / Real.log 2 + 10) * (1 / n) * n = (Real.log 5 + Real.log n) / Real.log 2 + 10 by field_simp; ring]
      linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ htend
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < n := (by exact_mod_cast hn); have h1 := hab hn
  rw [Real.norm_eq_abs, show (a n : ℝ) / n - 4 / 3 = (6 * a n - 8 * n) / (6 * n) by field_simp; ring,
    abs_div, abs_of_pos (by positivity : (0 : ℝ) < 6 * n), div_le_div_iff₀ (by positivity) hnpos]
  have : 0 ≤ Real.logb 2 (4 * n + 1) := Real.logb_nonneg (by norm_num) (by linarith); nlinarith

end OMA.P_a285962

theorem OMA.solution : type_of% @OMA.S_oeis_a285962.main := OMA.P_a285962.conjecture

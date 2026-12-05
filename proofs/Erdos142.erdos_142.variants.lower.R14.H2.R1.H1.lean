import OMAReductions.R_Erdos142_erdos_142_variants_lower_R14_H2_R1

/-!
# Proof of `Erdos142.erdos_142.variants.lower.R14.H2.R1.H1`

Transfers pure-`ℕ` dyadic binary-log `ZMod p` bounds to the real `ε * (p / Real.log p)` bound
for all `k ≥ 4` and `ε > 0`.
-/

private lemma log_prime_lt_log2_add_one {p : ℕ} (hp : p.Prime) :
    Real.log (p : ℝ) < (Nat.log 2 p + 1 : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlt : (p : ℝ) < (2 : ℝ) ^ (Nat.log 2 p + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) p
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  calc
    Real.log (p : ℝ) < Real.log ((2 : ℝ) ^ (Nat.log 2 p + 1)) :=
      Real.log_lt_log hp_pos hlt
    _ = ((Nat.log 2 p + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
    _ = (Nat.log 2 p + 1 : ℝ) * Real.log 2 := by push_cast; rfl
    _ < (Nat.log 2 p + 1 : ℝ) * 1 :=
      mul_lt_mul_of_pos_left hlog2 (by positivity)
    _ = (Nat.log 2 p + 1 : ℝ) := mul_one _

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R14_H2_R1.H1 := by
  intro hdyad k hk ε hε
  set m : ℕ := ⌈ε⁻¹⌉₊
  have hm_ge : ε⁻¹ ≤ (2 : ℝ) ^ m := by
    have h1 : ε⁻¹ ≤ (m : ℝ) := Nat.le_ceil ε⁻¹
    have h2 : (m : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := m))
    exact h1.trans h2
  have hinv_le : (1 : ℝ) / (2 : ℝ) ^ m ≤ ε := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [div_le_iff₀ h2pos]
    have h := mul_le_mul_of_nonneg_left hm_ge hε.le
    rw [mul_inv_cancel₀ hε.ne'] at h
    linarith
  obtain ⟨P₀, hP₀⟩ := hdyad k m
  refine ⟨P₀, fun p hp hpP E hE => ?_⟩
  have hk_le : k ≤ 2 ^ (k + 2) :=
    (Nat.le_add_right k 2).trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := k + 2)))
  have hE' : ∀ a d : ZMod p, d ≠ 0 →
      ∃ j : Fin (2 ^ (k + 2)), a + (j.val : ZMod p) * d ∉ E := by
    intro a d hd
    obtain ⟨j, hj⟩ := hE a d hd
    exact ⟨Fin.castLE hk_le j, hj⟩
  have hnat : 2 ^ m * (Nat.log 2 p + 1) * E.card ≤ p := hP₀ p hp hpP E hE'
  have hreal : (2 : ℝ) ^ m * (Nat.log 2 p + 1 : ℝ) * (E.card : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast hnat
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlog_lt : Real.log (p : ℝ) < (Nat.log 2 p + 1 : ℝ) := log_prime_lt_log2_add_one hp
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hmul : (2 : ℝ) ^ m * Real.log (p : ℝ) * (E.card : ℝ) ≤ (p : ℝ) := by
    have hle : (2 : ℝ) ^ m * Real.log (p : ℝ) ≤ (2 : ℝ) ^ m * (Nat.log 2 p + 1 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_lt.le h2pos.le
    exact (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans hreal
  have hstep : (E.card : ℝ) ≤ (1 / (2 : ℝ) ^ m) * ((p : ℝ) / Real.log (p : ℝ)) := by
    have hden : (0 : ℝ) < (2 : ℝ) ^ m * Real.log (p : ℝ) := mul_pos h2pos hlog_pos
    rw [show (1 / (2 : ℝ) ^ m) * ((p : ℝ) / Real.log (p : ℝ)) =
      (p : ℝ) / ((2 : ℝ) ^ m * Real.log (p : ℝ)) by ring]
    rw [le_div_iff₀ hden]
    linarith
  exact hstep.trans (mul_le_mul_of_nonneg_right hinv_le (div_nonneg (Nat.cast_nonneg _) hlog_pos.le))

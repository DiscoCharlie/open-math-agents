import OMAReductions.R_Erdos104_erdos_104_R1_H1_R1_H2_R1_H1_R1

private lemma exists_dyadic_le {x : ℝ} (hx : 0 < x) :
    ∃ r : ℕ, (1 : ℝ) / 2 ^ (r + 1) ≤ x := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / x)
  refine ⟨k, ?_⟩
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  rw [div_le_iff₀ hpos]
  have hpow : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by
    have hnat : k < 2 ^ (k + 1) :=
      lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k))
    exact_mod_cast hnat
  have h1 : 1 < x * (k : ℝ) := by
    have := (div_lt_iff₀ hx).mp hk
    linarith
  have h2 : x * (k : ℝ) < x * (2 : ℝ) ^ (k + 1) := mul_lt_mul_of_pos_left hpow hx
  linarith

theorem OMA.solution : OMA.R_Erdos104_erdos_104_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro hdyad d e hd he
  obtain ⟨r, hr⟩ := exists_dyadic_le hd
  obtain ⟨s, hs⟩ := exists_dyadic_le he
  obtain ⟨N, hN⟩ := hdyad r s
  refine ⟨N, fun Q hQ hbox T hT => ?_⟩
  have hT' : ∀ c ∈ T, (c.radius = 1 ∧ {p ∈ (Q : Set _) | p ∈ c}.ncard = 3 ∧
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ c → b ∈ c → dist a b ≠ 2) ∧
      (∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ a ∈ c ∧ b ∈ c ∧ dist a b < (1 / 2 : ℝ))) ∧
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ c → b ∈ c → (1 : ℝ) / 2 ^ (r + 1) ≤ dist a b) :=
    fun c hc => ⟨(hT c hc).1, fun a ha b hb hab hac hbc => le_trans hr ((hT c hc).2 a ha b hb hab hac hbc)⟩
  have hnat := hN Q hQ hbox T hT'
  have hnatR : ((2 ^ (s + 1) : ℕ) : ℝ) * (T.card : ℝ) ≤ (Q.card : ℝ) ^ 2 := by exact_mod_cast hnat
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (s + 1) := by positivity
  have hcast : ((2 ^ (s + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (s + 1) := by norm_cast
  rw [hcast] at hnatR
  have h1 : (T.card : ℝ) ≤ ((1 : ℝ) / (2 : ℝ) ^ (s + 1)) * (Q.card : ℝ) ^ 2 := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ h2pos]
    linarith
  have h2 : ((1 : ℝ) / (2 : ℝ) ^ (s + 1)) * (Q.card : ℝ) ^ 2 ≤ e * (Q.card : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  linarith

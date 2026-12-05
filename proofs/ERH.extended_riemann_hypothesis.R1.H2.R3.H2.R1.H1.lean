import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R3_H2_R1

/-!
# Proof of `ERH.extended_riemann_hypothesis.R1.H2.R3.H2.R1.H1`

Transfers dyadic-precision eventual `≤ 1` Taylor coefficient bounds to uniform-`C` bounds for all
`j : ℕ` and all derivative orders `k : ℕ`.
-/

open NumberField in
theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R3_H2_R1.H1 := by
  intro hdyad K _ _ j
  obtain ⟨m, hm_ge, K₀, htail⟩ := hdyad K j
  have hj_le : j ≤ 2 ^ (j + 1) :=
    (Nat.le_succ j).trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := j + 1)))
  have hj1_le : (j + 1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
    exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := j + 1))
  have hinv_le : (1 : ℝ) / (2 : ℝ) ^ (j + 1) ≤ 1 / (j + 1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) hj1_le
  set A : ℂ := ((2 + (2 : ℝ) ^ m : ℝ) : ℂ)
  set F : ℂ → ℂ := fun z => ((z - 1) * dedekindZeta K z)⁻¹
  set R_j : ℝ := (2 : ℝ) ^ m + 3 / 2 - 1 / (j + 1 : ℝ)
  set R_d : ℝ := (2 : ℝ) ^ m + 3 / 2 - 1 / (2 : ℝ) ^ (j + 1)
  have hRj_nonneg : 0 ≤ R_j := by
    have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hinv1 : (1 : ℝ) / (j + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    dsimp [R_j]
    linarith
  have hR_le : R_j ≤ R_d := by
    dsimp [R_j, R_d]
    linarith
  let term : ℕ → ℝ := fun k => ‖iteratedDeriv k F A / k.factorial‖ * R_j ^ k
  have hterm_nonneg : ∀ k, 0 ≤ term k := fun k =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hRj_nonneg k)
  refine ⟨m, hj_le.trans hm_ge, max 1 (∑ i ∈ Finset.range K₀, term i), fun k => ?_⟩
  change term k ≤ max 1 (∑ i ∈ Finset.range K₀, term i)
  by_cases hk : k < K₀
  · have hmem : k ∈ Finset.range K₀ := Finset.mem_range.mpr hk
    have hle_sum : term k ≤ ∑ i ∈ Finset.range K₀, term i :=
      Finset.single_le_sum (fun i _ => hterm_nonneg i) hmem
    exact hle_sum.trans (le_max_right _ _)
  · push_neg at hk
    have hk_pow : R_j ^ k ≤ R_d ^ k := pow_le_pow_left₀ hRj_nonneg hR_le k
    have h1 : term k ≤ ‖iteratedDeriv k F A / k.factorial‖ * R_d ^ k :=
      mul_le_mul_of_nonneg_left hk_pow (norm_nonneg _)
    have h2 : ‖iteratedDeriv k F A / k.factorial‖ * R_d ^ k ≤ 1 := htail k hk
    exact (h1.trans h2).trans (le_max_left _ _)

import OMAReductions.R_Erdos30_erdos_30_R4_H2_R1

/-!
# Proof of `Erdos30.erdos_30.R4.H2.R1.H1`

Derives strict growth of `Chebyshev.psi` on `[n - n ^ δ, n]` from pure-`ℕ` dyadic prime-power
witnesses `(n - q) ^ (2 ^ (m + 1)) < n`.
-/

private lemma psi_lt_of_primePow_in_interval {y : ℝ} {n q : ℕ}
    (hq : IsPrimePow q) (hyq : y < (q : ℝ)) (hqn : q ≤ n) :
    Chebyshev.psi y < Chebyshev.psi (n : ℝ) := by
  have hfloor_lt : ⌊y⌋₊ < q := by
    by_cases hy0 : y < 0
    · rw [Nat.floor_of_nonpos hy0.le]
      exact Nat.pos_of_ne_zero hq.ne_zero
    · push_neg at hy0
      by_contra hle
      push_neg at hle
      have h1 : (q : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hle
      have h2 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
      linarith
  have hq_mem : q ∈ Finset.Ioc 0 n :=
    Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hq.ne_zero, hqn⟩
  have hsub : Finset.Ioc 0 ⌊y⌋₊ ⊆ (Finset.Ioc 0 n).erase q := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ioc.mpr ⟨hk.1, by omega⟩⟩
  have hlam_pos : 0 < ArithmeticFunction.vonMangoldt q :=
    lt_of_le_of_ne ArithmeticFunction.vonMangoldt_nonneg
      (Ne.symm (by
        rw [ne_eq, ArithmeticFunction.vonMangoldt_eq_zero_iff]
        exact not_not.mpr hq))
  unfold Chebyshev.psi
  rw [Nat.floor_natCast]
  have hsum_le :
      ∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, ArithmeticFunction.vonMangoldt k ≤
        ∑ k ∈ (Finset.Ioc 0 n).erase q, ArithmeticFunction.vonMangoldt k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hsplit :
      ∑ k ∈ (Finset.Ioc 0 n).erase q, ArithmeticFunction.vonMangoldt k +
          ArithmeticFunction.vonMangoldt q =
        ∑ k ∈ Finset.Ioc 0 n, ArithmeticFunction.vonMangoldt k :=
    Finset.sum_erase_add _ _ hq_mem
  linarith

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R4_H2_R1.H1 := by
  intro hpp δ hδ_pos _hδ_lt
  set m : ℕ := ⌈δ⁻¹⌉₊
  have hinv_le : (1 : ℝ) / (2 : ℝ) ^ (m + 1) ≤ δ := by
    have h1 : δ⁻¹ ≤ (m : ℝ) := Nat.le_ceil δ⁻¹
    have h2 : (m : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast (Nat.le_succ m).trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := m + 1)))
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    rw [div_le_iff₀ h2pos]
    have h := mul_le_mul_of_nonneg_left (h1.trans h2) hδ_pos.le
    rw [mul_inv_cancel₀ hδ_pos.ne'] at h
    linarith
  obtain ⟨N, hN⟩ := hpp m
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  obtain ⟨q, hq, hqn, hpow⟩ := hN n hnN
  set e : ℕ := 2 ^ (m + 1)
  have he_pos : (0 : ℝ) < (e : ℝ) := by positivity
  have hpow_real : ((n - q : ℕ) : ℝ) ^ (e : ℝ) < (n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hpow
  have hroot : ((n - q : ℕ) : ℝ) < (n : ℝ) ^ ((1 : ℝ) / (e : ℝ)) := by
    have h := Real.rpow_lt_rpow (by positivity) hpow_real (show (0 : ℝ) < 1 / (e : ℝ) by positivity)
    rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel he_pos.ne', Real.rpow_one] at h
    exact h
  have hpow_mono : (n : ℝ) ^ ((1 : ℝ) / (e : ℝ)) ≤ (n : ℝ) ^ δ := by
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
    simpa [e] using hinv_le
  have hsub_cast : ((n - q : ℕ) : ℝ) = (n : ℝ) - (q : ℝ) := Nat.cast_sub hqn
  have hyq : (n : ℝ) - (n : ℝ) ^ δ < (q : ℝ) := by linarith
  exact psi_lt_of_primePow_in_interval hq hyq hqn

import OMAReductions.R_Erdos241_erdos_241_variants_generalization_R1_H2_R1_H2_R1

open Filter Asymptotics Finset

theorem OMA.solution : OMA.R_Erdos241_erdos_241_variants_generalization_R1_H2_R1_H2_R1.H1 := by
  classical
  intro g h hh hall
  choose M hM using fun k => Filter.eventually_atTop.mp (hall k)
  let K : ℕ → Finset ℕ := fun N => (Finset.range (N + 1)).filter (fun k => M k ≤ N)
  let ε : ℕ → ℝ := fun N =>
    if hne : (K N).Nonempty then (1 : ℝ) / ((((K N).max' hne : ℕ) : ℝ) + 1) else 1
  refine ⟨ε, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    rcases exists_nat_gt c⁻¹ with ⟨k₀, hk₀⟩
    have hk₀_le : (1 : ℝ) / ((k₀ : ℝ) + 1) ≤ c := by
      have hpos : (0 : ℝ) < (k₀ : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hpos]
      have hlt : c⁻¹ < (k₀ : ℝ) + 1 := lt_trans hk₀ (by linarith)
      have := mul_le_mul_of_nonneg_left hlt.le hc.le
      rwa [mul_inv_cancel₀ hc.ne'] at this
    rw [Filter.eventually_atTop]
    refine ⟨max (M k₀) k₀, fun N hN => ?_⟩
    have hk₀_mem : k₀ ∈ K N := by
      simp only [K, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, le_trans (le_max_left _ _) hN⟩
    have hne : (K N).Nonempty := ⟨k₀, hk₀_mem⟩
    have hle_max : k₀ ≤ (K N).max' hne := Finset.le_max' (K N) k₀ hk₀_mem
    have hε_eq : ε N = (1 : ℝ) / ((((K N).max' hne : ℕ) : ℝ) + 1) := dif_pos hne
    have hε_nonneg : 0 ≤ ε N := by rw [hε_eq]; positivity
    rw [Real.norm_of_nonneg hε_nonneg, Real.norm_of_nonneg zero_le_one, mul_one, hε_eq]
    have hden : (k₀ : ℝ) + 1 ≤ (((K N).max' hne : ℕ) : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ hle_max
    exact le_trans (one_div_le_one_div_of_le (by positivity) hden) hk₀_le
  · rw [Filter.eventually_atTop]
    refine ⟨M 0, fun N hN => ?_⟩
    have h0_mem : 0 ∈ K N := by
      simp only [K, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.succ_pos N, hN⟩
    have hne : (K N).Nonempty := ⟨0, h0_mem⟩
    have hmax_mem : (K N).max' hne ∈ K N := Finset.max'_mem (K N) hne
    have hMN : M ((K N).max' hne) ≤ N := (Finset.mem_filter.mp hmax_mem).2
    have hε_eq : ε N = (1 : ℝ) / ((((K N).max' hne : ℕ) : ℝ) + 1) := dif_pos hne
    rw [hε_eq]
    exact hM ((K N).max' hne) N hMN

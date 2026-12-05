import OMAReductions.R_RiemannZetaValues_irrational_odd_R1_H3_R1_H2_R1

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_odd_R1_H3_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro n hn
    have hgt1 : 1 < 2 * n + 1 := by omega
    have h1 : Summable (fun k : ℕ => ((k : ℝ) ^ (2 * n + 1))⁻¹) :=
      Real.summable_nat_pow_inv.mpr hgt1
    have h2 : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ (2 * n + 1))⁻¹) :=
      (summable_nat_add_iff 1).mpr h1
    have hsum : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1)) := by
      simpa only [one_div, Nat.cast_add, Nat.cast_one] using h2
    have hle : ∑ k ∈ Finset.range 2, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1) ≤
        ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1) :=
      hsum.sum_le_tsum (Finset.range 2) (fun k _ => by positivity)
    have hpos : (0 : ℝ) < (1 : ℝ) / ((1 : ℝ) + 1) ^ (2 * n + 1) := by positivity
    have htwo : ∑ k ∈ Finset.range 2, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1) =
        1 + (1 : ℝ) / ((1 : ℝ) + 1) ^ (2 * n + 1) := by
      simp [Finset.sum_range_succ]
    linarith
  · intro ε hε
    rcases exists_nat_gt ε⁻¹ with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have hlt : ε⁻¹ < (m : ℝ) + 1 := lt_trans hm (by linarith)
    have := mul_le_mul_of_nonneg_left hlt.le hε.le
    rwa [mul_inv_cancel₀ hε.ne'] at this

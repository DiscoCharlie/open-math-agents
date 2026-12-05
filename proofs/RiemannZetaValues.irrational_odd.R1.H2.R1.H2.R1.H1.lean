import OMAReductions.R_RiemannZetaValues_irrational_odd_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_odd_R1_H2_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ 5)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    have h2 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 5)⁻¹) :=
      (summable_nat_add_iff 1).mpr h1
    have hsum : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 5) := by
      simpa only [one_div, Nat.cast_add, Nat.cast_one] using h2
    have hle : ∑ n ∈ Finset.range 2, (1 : ℝ) / ((n : ℝ) + 1) ^ 5 ≤
        ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 5 :=
      hsum.sum_le_tsum (Finset.range 2) (fun n _ => by positivity)
    have h2 : (1 : ℝ) < ∑ n ∈ Finset.range 2, (1 : ℝ) / ((n : ℝ) + 1) ^ 5 := by
      simp [Finset.sum_range_succ]
    linarith
  · intro m p q _ _ hpos hlt
    exact ⟨(p : ℤ), (q : ℤ), by simpa using hpos, by simpa using hlt⟩

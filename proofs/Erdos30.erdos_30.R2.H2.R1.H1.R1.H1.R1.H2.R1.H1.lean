import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro η hη
    rcases exists_nat_gt η⁻¹ with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have hlt : η⁻¹ < (k : ℝ) + 3 := lt_trans hk (by linarith)
    have := mul_le_mul_of_nonneg_left hlt.le hη.le
    rwa [mul_inv_cancel₀ hη.ne'] at this
  · intro n p η hp hpn hxp
    set x : ℝ := (n : ℝ) - (n : ℝ) ^ η
    have hxn : x ≤ (n : ℝ) := by
      dsimp only [x]
      linarith [Real.rpow_nonneg (Nat.cast_nonneg n) η]
    have hfl_le : ⌊x⌋₊ ≤ n := by
      have := Nat.floor_mono hxn
      simpa [Nat.floor_natCast] using this
    have hfl_lt : ⌊x⌋₊ < p := by
      by_cases hx0 : 0 ≤ x
      · have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
        have : (⌊x⌋₊ : ℝ) < (p : ℝ) := lt_of_le_of_lt hle hxp
        exact_mod_cast this
      · rw [Nat.floor_of_nonpos (le_of_not_ge hx0)]
        exact hp.pos
    unfold Chebyshev.theta
    rw [Nat.floor_natCast]
    let S₁ := (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime
    let S₂ := (Finset.Ioc 0 n).filter Nat.Prime
    have hsub : S₁ ⊆ S₂ := by
      intro q hq
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_Ioc] at hq ⊢
      exact ⟨⟨hq.1.1, le_trans hq.1.2 hfl_le⟩, hq.2⟩
    have hp_mem : p ∈ S₂ := by
      simp only [S₂, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hp.pos, hpn⟩, hp⟩
    have hp_not : p ∉ S₁ := by
      simp only [S₁, Finset.mem_filter, Finset.mem_Ioc]
      intro h; omega
    have hlog_pos : 0 < Real.log (p : ℝ) := by
      apply Real.log_pos; exact_mod_cast hp.one_lt
    have hnonneg : ∀ q ∈ S₂, 0 ≤ Real.log (q : ℝ) := fun q hq => by
      apply Real.log_nonneg; exact_mod_cast (Finset.mem_filter.mp hq).2.one_le
    exact Finset.sum_lt_sum_of_subset hsub hp_mem hp_not hlog_pos (fun q hq _ => hnonneg q hq)

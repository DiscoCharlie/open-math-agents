import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n p hp hpn hgap
  set x : ℝ := (n : ℝ) - Real.sqrt (n : ℝ) / 8
  have hsq_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have : (Nat.sqrt n) ^ 2 ≤ n := by
      rw [sq]; exact Nat.sqrt_le n
    exact_mod_cast this
  have hxp : x < (p : ℝ) := by
    have hgap_r : (8 : ℝ) * ((n : ℝ) - (p : ℝ)) < (Nat.sqrt n : ℝ) := by
      have : (8 * (n - p) : ℕ) < Nat.sqrt n := hgap
      have hcast : ((8 * (n - p) : ℕ) : ℝ) < (Nat.sqrt n : ℝ) := by exact_mod_cast this
      rw [Nat.cast_mul, Nat.cast_sub hpn] at hcast
      simpa using hcast
    dsimp only [x]
    linarith
  have hxn : x ≤ (n : ℝ) := by
    dsimp only [x]
    linarith [Real.sqrt_nonneg (n : ℝ)]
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
    apply Real.log_pos
    exact_mod_cast hp.one_lt
  have hnonneg : ∀ q ∈ S₂, 0 ≤ Real.log (q : ℝ) := fun q hq => by
    apply Real.log_nonneg
    have hq1 : 1 ≤ q := (Finset.mem_filter.mp hq).2.one_le
    exact_mod_cast hq1
  exact Finset.sum_lt_sum_of_subset hsub hp_mem hp_not hlog_pos (fun q hq _ => hnonneg q hq)

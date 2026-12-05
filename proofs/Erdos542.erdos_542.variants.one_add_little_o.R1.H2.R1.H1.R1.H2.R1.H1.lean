import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H1_R1_H2_R1

open Finset Filter
open scoped Topology

theorem OMA.solution :
    OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro p hall
  choose M hM using fun k => Filter.eventually_atTop.mp (hall k)
  let K : ℕ → Finset ℕ := fun n => (Finset.range (n + 1)).filter (fun k => M k ≤ n)
  let o : ℕ → ℝ := fun n =>
    if hne : (K n).Nonempty then (1 : ℝ) / ((((K n).max' hne : ℕ) : ℝ) + 1) else (n : ℝ)
  refine ⟨o, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    rcases exists_nat_gt ε⁻¹ with ⟨k₀, hk₀⟩
    have hk₀_lt : (1 : ℝ) / ((k₀ : ℝ) + 1) < ε := by
      have hpos : (0 : ℝ) < (k₀ : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have hlt : ε⁻¹ < (k₀ : ℝ) + 1 := lt_trans hk₀ (by linarith)
      have := mul_lt_mul_of_pos_left hlt hε
      rwa [mul_inv_cancel₀ hε.ne'] at this
    refine ⟨max (M k₀) k₀, fun n hn => ?_⟩
    have hk₀_mem : k₀ ∈ K n := by
      simp only [K, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, le_trans (le_max_left _ _) hn⟩
    have hne : (K n).Nonempty := ⟨k₀, hk₀_mem⟩
    have hle_max : k₀ ≤ (K n).max' hne := Finset.le_max' (K n) k₀ hk₀_mem
    have ho_eq : o n = (1 : ℝ) / ((((K n).max' hne : ℕ) : ℝ) + 1) := dif_pos hne
    rw [Real.dist_eq, sub_zero, ho_eq, abs_of_nonneg (by positivity)]
    have hden : (k₀ : ℝ) + 1 ≤ (((K n).max' hne : ℕ) : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ hle_max
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hden) hk₀_lt
  · intro n A hA hpA
    by_cases hne : (K n).Nonempty
    · have hmax_mem : (K n).max' hne ∈ K n := Finset.max'_mem (K n) hne
      have hMn : M ((K n).max' hne) ≤ n := (Finset.mem_filter.mp hmax_mem).2
      have ho_eq : o n = (1 : ℝ) / ((((K n).max' hne : ℕ) : ℝ) + 1) := dif_pos hne
      rw [ho_eq]
      exact hM ((K n).max' hne) n hMn A hA hpA
    · have ho_eq : o n = (n : ℝ) := dif_neg hne
      rw [ho_eq]
      have hsub : A ⊆ Finset.Icc 1 n := hA.1
      have hle_one : ∀ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ 1 := fun a ha => by
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hsub ha)).1
        have har : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
        exact div_le_one_of_le₀ har (by positivity)
      have hsum_le : ∑ a ∈ A, (1 : ℝ) / a ≤ (A.card : ℝ) := by
        calc ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ ∑ _a ∈ A, (1 : ℝ) := Finset.sum_le_sum hle_one
          _ = (A.card : ℝ) := by simp
      have hcard : A.card ≤ n := by
        calc A.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
          _ = n := by simp
      have hcard_r : (A.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
      linarith

import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1

open Set Topology Metric

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro n M _ _ _ p k hk hkn
  have hn3 : 3 ≤ n := by omega
  refine ⟨hn3, ?_⟩
  let e := chartAt (EuclideanSpace ℝ (Fin n)) p
  have hmem : e p ∈ e.target := e.map_source (mem_chart_source _ p)
  rcases Metric.isOpen_iff.mp e.open_target (e p) hmem with ⟨r, hr, hball⟩
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hv_norm : ‖v‖ = 1 := by
    simp [v]
  let y : ℕ → EuclideanSpace ℝ (Fin n) := fun m => e p + (r / ((m : ℝ) + 2)) • v
  have hy_mem : ∀ m : ℕ, y m ∈ e.target := fun m => by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y m - e p = (r / ((m : ℝ) + 2)) • v := by simp [y]
    rw [hsub, norm_smul, hv_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    have hm2 : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact div_lt_self hr hm2
  have hy_inj : Function.Injective y := by
    intro m₁ m₂ h
    have hsmul : (r / ((m₁ : ℝ) + 2)) • v = (r / ((m₂ : ℝ) + 2)) • v := by
      simpa [y] using h
    have hcoeff : r / ((m₁ : ℝ) + 2) = r / ((m₂ : ℝ) + 2) := by
      have hv0 : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
      exact smul_left_injective ℝ hv0 hsmul
    have hden : (m₁ : ℝ) + 2 = (m₂ : ℝ) + 2 := by
      have h1 : (0 : ℝ) < (m₁ : ℝ) + 2 := by positivity
      have h2 : (0 : ℝ) < (m₂ : ℝ) + 2 := by positivity
      have hmul : r * ((m₂ : ℝ) + 2) = r * ((m₁ : ℝ) + 2) := by
        have := (div_eq_div_iff h1.ne' h2.ne').mp hcoeff
        linarith
      exact (mul_left_cancel₀ hr.ne' hmul).symm
    exact_mod_cast (by linarith : (m₁ : ℝ) = (m₂ : ℝ))
  let f : ℕ → M := fun m => e.symm (y m)
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ h
    apply hy_inj
    have := congrArg e h
    rwa [e.right_inv (hy_mem m₁), e.right_inv (hy_mem m₂)] at this
  have hf_mem : Set.range f ⊆ ({p} : Set M)ᶜ := by
    rintro _ ⟨m, rfl⟩ hp_eq
    have heq : y m = e p := by
      calc y m = e (e.symm (y m)) := (e.right_inv (hy_mem m)).symm
        _ = e p := congrArg e hp_eq
    have h0 : (r / ((m : ℝ) + 2)) • v = 0 := by
      have : e p + (r / ((m : ℝ) + 2)) • v = e p + 0 := by simpa [y] using heq
      exact add_left_cancel this
    have hnorm0 := congrArg norm h0
    rw [norm_smul, hv_norm, mul_one, norm_zero, Real.norm_of_nonneg (by positivity)] at hnorm0
    have hpos : (0 : ℝ) < r / ((m : ℝ) + 2) := by positivity
    linarith
  exact (Set.infinite_range_of_injective hf_inj).mono hf_mem

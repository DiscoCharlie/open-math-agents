import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1

open Set Topology Metric

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro M _ _ _ hconn
  have hne : Nonempty M := inferInstance
  refine ⟨hne, ?_⟩
  rcases hne with ⟨p⟩
  let e := chartAt (EuclideanSpace ℝ (Fin 3)) p
  have hmem : e p ∈ e.target := e.map_source (mem_chart_source _ p)
  rcases Metric.isOpen_iff.mp e.open_target (e p) hmem with ⟨r, hr, hball⟩
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hv_norm : ‖v‖ = 1 := by simp [v]
  let y : ℕ → EuclideanSpace ℝ (Fin 3) := fun m => e p + (r / ((m : ℝ) + 2)) • v
  have hy_mem : ∀ m : ℕ, y m ∈ e.target := fun m => by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y m - e p = (r / ((m : ℝ) + 2)) • v := by simp [y]
    rw [hsub, norm_smul, hv_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    have hm2 : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact div_lt_self hr hm2
  have hy_inj : Function.Injective y := by
    intro m₁ m₂ h
    have hsmul : (r / ((m₁ : ℝ) + 2)) • v = (r / ((m₂ : ℝ) + 2)) • v := by simpa [y] using h
    have hcoeff : r / ((m₁ : ℝ) + 2) = r / ((m₂ : ℝ) + 2) := by
      have hv0 : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
      exact smul_left_injective ℝ hv0 hsmul
    have hden : (m₁ : ℝ) + 2 = (m₂ : ℝ) + 2 := by
      have h1 : (0 : ℝ) < (m₁ : ℝ) + 2 := by positivity
      have h2 : (0 : ℝ) < (m₂ : ℝ) + 2 := by positivity
      have hmul : r * ((m₂ : ℝ) + 2) = r * ((m₁ : ℝ) + 2) := by
        have := (div_eq_div_iff h1.ne' h2.ne').mp hcoeff; linarith
      exact (mul_left_cancel₀ hr.ne' hmul).symm
    exact_mod_cast (by linarith : (m₁ : ℝ) = (m₂ : ℝ))
  let f : ℕ → M := fun m => e.symm (y m)
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ h
    apply hy_inj
    have := congrArg e h
    rwa [e.right_inv (hy_mem m₁), e.right_inv (hy_mem m₂)] at this
  exact Infinite.of_injective f hf_inj

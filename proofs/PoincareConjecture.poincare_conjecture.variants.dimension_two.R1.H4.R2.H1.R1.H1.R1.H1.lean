import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H1_R1_H1_R1

open scoped Manifold ContDiff

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H1_R1_H1_R1.H1 := by
  constructor
  · intro M _ _ cs _ _
    refine ⟨cs, ?_⟩
    have hgrp : HasGroupoid M (contDiffGroupoid ∞ (𝓡 2)) := ⟨fun {e₁ e₂} _ _ => by
      have hsrc : (𝓡 2).symm ⁻¹' (e₁.symm ≫ₕ e₂).source ∩ Set.range (𝓡 2) = ∅ := by
        ext y
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨hy, _⟩
        exact IsEmpty.false (e₁.symm ((𝓡 2).symm y))
      have htgt : (𝓡 2).symm ⁻¹' (e₁.symm ≫ₕ e₂).target ∩ Set.range (𝓡 2) = ∅ := by
        ext y
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨hy, _⟩
        exact IsEmpty.false (e₂.symm ((𝓡 2).symm y))
      refine ⟨?_, ?_⟩
      · change ContDiffOn ℝ ∞ _ ((𝓡 2).symm ⁻¹' (e₁.symm ≫ₕ e₂).source ∩ Set.range (𝓡 2))
        rw [hsrc]
        exact contDiffOn_empty
      · change ContDiffOn ℝ ∞ _ ((𝓡 2).symm ⁻¹' (e₁.symm ≫ₕ e₂).target ∩ Set.range (𝓡 2))
        rw [htgt]
        exact contDiffOn_empty⟩
    exact { toHasGroupoid := hgrp }
  · intro M _ _ hne
    obtain ⟨x⟩ := hne
    let e := chartAt (EuclideanSpace ℝ (Fin 2)) x
    have hx_mem : e x ∈ e.target := e.map_source (mem_chart_source _ x)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x) hx_mem
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hu_norm : ‖u‖ = 1 := by simp [u]
    let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun n => e x + (r / ((n : ℝ) + 2)) • u
    have hg_mem : ∀ n : ℕ, g n ∈ e.target := fun n => by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : g n - e x = (r / ((n : ℝ) + 2)) • u := by simp [g]
      rw [hsub, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_lt_self hr hden
    have hg_inj : Function.Injective g := by
      intro m n hmn
      have h1 : (r / ((m : ℝ) + 2)) • u = (r / ((n : ℝ) + 2)) • u := by
        simpa [g] using hmn
      have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
      simp only [PiLp.smul_apply, smul_eq_mul, u, EuclideanSpace.single_apply, ite_true, mul_one] at h2
      have hm0 : (m : ℝ) + 2 ≠ 0 := by positivity
      have hn0 : (n : ℝ) + 2 ≠ 0 := by positivity
      have hr0 : r ≠ 0 := hr.ne'
      have h3 : (m : ℝ) + 2 = (n : ℝ) + 2 := by
        have := (div_eq_div_iff hm0 hn0).mp h2
        nlinarith
      exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
    have hf_inj : Function.Injective (fun n => e.symm (g n)) := by
      intro m n hmn
      have hinv := congr_arg e hmn
      rw [e.right_inv (hg_mem m), e.right_inv (hg_mem n)] at hinv
      exact hg_inj hinv
    exact Infinite.of_injective _ hf_inj

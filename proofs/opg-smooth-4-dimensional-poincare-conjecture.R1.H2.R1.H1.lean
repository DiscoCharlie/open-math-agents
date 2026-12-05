import OMAReductions.R_opg_smooth_4_dimensional_poincare_conjecture_R1_H2_R1

open Metric

theorem OMA.solution : OMA.R_opg_smooth_4_dimensional_poincare_conjecture_R1_H2_R1.H1 := by
  intro M _ ⟨e⟩
  have hS_ne : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp [Metric.mem_sphere]⟩⟩
  have hS_inf : Infinite (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
    let g : ℕ → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := fun n =>
      let θ : ℝ := 1 / ((n : ℝ) + 2)
      ⟨Real.cos θ • EuclideanSpace.single 0 1 + Real.sin θ • EuclideanSpace.single 1 1, by
        rw [Metric.mem_sphere, dist_zero_right]
        have hsq : ‖Real.cos θ • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 5)) +
            Real.sin θ • EuclideanSpace.single 1 1‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_five, Real.cos_sq_add_sin_sq]
        have hnn : 0 ≤ ‖Real.cos θ • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 5)) +
            Real.sin θ • EuclideanSpace.single 1 1‖ := norm_nonneg _
        nlinarith⟩
    have hg_inj : Function.Injective g := by
      intro m n hmn
      have hc := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 => x.1.ofLp 1) hmn
      simp only [g, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul] at hc
      have hsin : Real.sin (1 / ((m : ℝ) + 2)) = Real.sin (1 / ((n : ℝ) + 2)) := by simpa using hc
      have hm_mem : 1 / ((m : ℝ) + 2) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        constructor
        · linarith [Real.pi_pos, show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]
        · have h1 : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
          linarith [Real.pi_gt_three]
      have hn_mem : 1 / ((n : ℝ) + 2) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        constructor
        · linarith [Real.pi_pos, show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
        · have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          linarith [Real.pi_gt_three]
      have heq := Real.injOn_sin hm_mem hn_mem hsin
      have hden : (m : ℝ) + 2 = (n : ℝ) + 2 := by
        have h1 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have := (div_eq_div_iff h1.ne' h2.ne').mp heq
        linarith
      exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
    exact Infinite.of_injective g hg_inj
  refine ⟨⟨e.symm (Classical.choice hS_ne)⟩, ?_, ⟨e.toHomotopyEquiv⟩⟩
  exact Infinite.of_injective (fun x => e.symm x) e.symm.injective

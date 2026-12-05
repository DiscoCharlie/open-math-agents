import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R1_H4_R1_H3_R1_H2_R1

/-!
# Proof of `PoincareConjecture.poincare_conjecture.variants.dimension_four.R1.H4.R1.H3.R1.H2.R1.H1`

Constructs an explicit radial homeomorphism `ℝ⁴ ≃ₜ Metric.ball c r` inside a local chart of a
nonempty 4-manifold `X`, yielding an open embedding `ℝ⁴ → X`, and derives `LocallyCompactSpace`,
`MetrizableSpace`, `ConnectedSpace`, and `Nonempty`.
-/

private noncomputable def radialBallHomeo (c : EuclideanSpace ℝ (Fin 4)) {r : ℝ} (hr : 0 < r) :
    EuclideanSpace ℝ (Fin 4) ≃ₜ Metric.ball c r where
  toFun v := ⟨c + (r / (1 + ‖v‖)) • v, by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr (by positivity))]
    have hden : 0 < 1 + ‖v‖ := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [norm_nonneg v]⟩
  invFun y := (1 / (r - ‖y.1 - c‖)) • (y.1 - c)
  left_inv v := by
    have hden : 0 < 1 + ‖v‖ := by positivity
    have hnorm : ‖c + (r / (1 + ‖v‖)) • v - c‖ = r * ‖v‖ / (1 + ‖v‖) := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hr hden), div_mul_eq_mul_div]
    have hsub : r - r * ‖v‖ / (1 + ‖v‖) = r / (1 + ‖v‖) := by
      field_simp [hden.ne']
      ring
    dsimp only
    rw [hnorm, hsub, add_sub_cancel_left, smul_smul]
    have hcancel : 1 / (r / (1 + ‖v‖)) * (r / (1 + ‖v‖)) = 1 := by
      have hpos : 0 < r / (1 + ‖v‖) := div_pos hr hden
      field_simp [hpos.ne']
    rw [hcancel, one_smul]
  right_inv y := by
    apply Subtype.ext
    have hy : ‖y.1 - c‖ < r := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp y.2
    have hrem : 0 < r - ‖y.1 - c‖ := sub_pos.mpr hy
    have hnorm : ‖(1 / (r - ‖y.1 - c‖)) • (y.1 - c)‖ = ‖y.1 - c‖ / (r - ‖y.1 - c‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hrem), one_div_mul_eq_div]
    have h1plus : 1 + ‖y.1 - c‖ / (r - ‖y.1 - c‖) = r / (r - ‖y.1 - c‖) := by
      field_simp [hrem.ne']
      ring
    dsimp only
    rw [hnorm, h1plus, smul_smul]
    have hcancel : r / (r / (r - ‖y.1 - c‖)) * (1 / (r - ‖y.1 - c‖)) = 1 := by
      field_simp [hr.ne', hrem.ne']
    rw [hcancel, one_smul, add_sub_cancel]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_const.add ?_
    exact (continuous_const.div (continuous_const.add continuous_norm)
      (fun v => (by positivity : (0 : ℝ) < 1 + ‖v‖).ne')).smul continuous_id
  continuous_invFun := by
    have hsub : Continuous (fun y : Metric.ball c r => y.1 - c) :=
      continuous_subtype_val.sub continuous_const
    refine (continuous_const.div (continuous_const.sub hsub.norm) fun y => ?_).smul hsub
    have hy : ‖y.1 - c‖ < r := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp y.2
    show r - ‖y.1 - c‖ ≠ 0
    linarith

open Set Topology TopologicalSpace in
theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro X _ _ _ _ _
  have hLC : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) X
  have hMet : MetrizableSpace X := TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  have hConn : ConnectedSpace X := PathConnectedSpace.connectedSpace
  have hNe : Nonempty X := inferInstance
  refine ⟨hLC, hMet, hConn, hNe, ?_⟩
  obtain ⟨x₀⟩ := hNe
  let e := chartAt (EuclideanSpace ℝ (Fin 4)) x₀
  have hmem : e x₀ ∈ e.target := e.map_source (mem_chart_source _ x₀)
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x₀) hmem
  let hb := radialBallHomeo (e x₀) hr_pos
  let f : EuclideanSpace ℝ (Fin 4) → X := fun v => e.symm (hb v).1
  refine ⟨f, ?_⟩
  have hsub_emb : IsOpenEmbedding (Subtype.val : Metric.ball (e x₀) r → EuclideanSpace ℝ (Fin 4)) :=
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  have h1 : IsOpenEmbedding (fun v : EuclideanSpace ℝ (Fin 4) => (hb v).1) :=
    hsub_emb.comp hb.isOpenEmbedding
  have htarget_emb : IsOpenEmbedding (fun y : e.target => e.symm y.1) := by
    let hhomeo : e.target ≃ₜ e.source := e.toHomeomorphSourceTarget.symm
    exact e.open_source.isOpenEmbedding_subtypeVal.comp hhomeo.isOpenEmbedding
  let g : EuclideanSpace ℝ (Fin 4) → e.target := fun v => ⟨(hb v).1, hball (hb v).2⟩
  have hg_cont : Continuous g := h1.continuous.subtype_mk _
  have hg_emb : IsOpenEmbedding g := by
    refine ⟨IsEmbedding.of_comp hg_cont continuous_subtype_val h1.isEmbedding, ?_⟩
    have hrange : range g = Subtype.val ⁻¹' range (fun v : EuclideanSpace ℝ (Fin 4) => (hb v).1) := by
      ext y
      constructor
      · rintro ⟨v, rfl⟩; exact ⟨v, rfl⟩
      · rintro ⟨v, hv⟩; exact ⟨v, Subtype.ext hv⟩
    rw [hrange]
    exact h1.isOpen_range.preimage continuous_subtype_val
  exact htarget_emb.comp hg_emb

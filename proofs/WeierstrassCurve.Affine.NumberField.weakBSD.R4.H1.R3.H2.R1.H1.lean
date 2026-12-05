import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3_H2_R1

/-!
Proof of `WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R3.H2.R1.H1`.

If `Module.finrank ℚ K ≠ 2`, then `1 < Module.finrank ℚ K` gives `3 ≤ Module.finrank ℚ K`.
When `Module.finrank ℚ K = 2`:
1. `algebraMap ℚ K` is not surjective (otherwise `Module.finrank ℚ K = 1`), yielding `α : K`
   outside `Set.range (algebraMap ℚ K)`.
2. Since `K` is finite over `ℚ`, `α` is integral over `ℚ`, so `(minpoly ℚ α).natDegree` divides
   `Module.finrank ℚ K = 2` via the tower law for `ℚ⟮α⟯ ⊆ K`, and cannot be `0` (as `minpoly`
   has positive degree) or `1` (which would force `α ∈ range (algebraMap ℚ K)`). Hence
   `(minpoly ℚ α).natDegree = 2`.
-/

namespace OMA.P_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3_H2_R1_H1

private lemma exists_quad_generator (K : Type) [Field K] [NumberField K]
    (h2 : Module.finrank ℚ K = 2) : ∃ α : K, (minpoly ℚ α).natDegree = 2 := by
  have hnot_surj : ¬ Function.Surjective (algebraMap ℚ K) := by
    intro hsurj
    have hbij : Function.Bijective (algebraMap ℚ K) := ⟨(algebraMap ℚ K).injective, hsurj⟩
    have h1 : Module.finrank ℚ K = 1 :=
      (Algebra.finrank_eq_one_iff_bijective_algebraMap).mpr hbij
    omega
  have hex : ∃ α : K, α ∉ Set.range (algebraMap ℚ K) := by
    by_contra hall
    push Not at hall
    exact hnot_surj hall
  obtain ⟨α, hα⟩ := hex
  have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have hdeg_pos : 0 < (minpoly ℚ α).natDegree := minpoly.natDegree_pos hint
  have hdeg_dvd : (minpoly ℚ α).natDegree ∣ Module.finrank ℚ K := by
    have h1 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set K)) =
        (minpoly ℚ α).natDegree := IntermediateField.adjoin.finrank hint
    rw [← h1]
    exact ⟨Module.finrank (IntermediateField.adjoin ℚ ({α} : Set K)) K,
      (Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set K)) K).symm⟩
  rw [h2] at hdeg_dvd
  have hdeg_le : (minpoly ℚ α).natDegree ≤ 2 := Nat.le_of_dvd (by decide) hdeg_dvd
  have hdeg_ne1 : (minpoly ℚ α).natDegree ≠ 1 := by
    intro h1
    have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
    have hmon : (minpoly ℚ α).leadingCoeff = 1 := minpoly.monic hint
    have hcoeff1 : (minpoly ℚ α).coeff 1 = 1 := by
      rw [← h1]; exact hmon
    have hroot : Polynomial.aeval α (minpoly ℚ α) = 0 := minpoly.aeval ℚ α
    rw [hlin, hcoeff1, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      map_one, one_mul, Polynomial.aeval_C] at hroot
    apply hα
    refine ⟨-((minpoly ℚ α).coeff 0), ?_⟩
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left hroot).symm
  exact ⟨α, by omega⟩

end OMA.P_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3_H2_R1_H1

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3_H2_R1.H1 := by
  intro K _ _ _ hgt
  by_cases h2 : Module.finrank ℚ K = 2
  · exact Or.inl ⟨h2,
      OMA.P_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3_H2_R1_H1.exists_quad_generator K h2⟩
  · exact Or.inr (by omega)

import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3_H1_R1

/-!
# Proof of `WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2.R3.H1.R1.H1`

Proves:
1. `Even (Module.finrank ℚ K)` whenever `K` is a number field containing `i` with `i ^ 2 = -1`.
2. `E.Δ = 16 * ((e₁ - e₂) * (e₂ - e₃) * (e₃ - e₁)) ^ 2` and pairwise distinctness of `e₁, e₂, e₃`
   from the 2-division cubic factorization and `E.IsElliptic`.
-/

private lemma even_finrank_of_sq_eq_neg_one (K : Type) [Field K] [NumberField K]
    {i : K} (hi : i ^ 2 = -1) : Even (Module.finrank ℚ K) := by
  let p : Polynomial ℚ := Polynomial.X ^ 2 + 1
  have hp_monic : p.Monic := by
    dsimp [p]
    exact Polynomial.monic_X_pow_add_C 1 (by norm_num)
  have hp_natDeg : p.natDegree = 2 := by
    dsimp [p]
    exact Polynomial.natDegree_X_pow_add_C
  have hp_aeval : Polynomial.aeval i p = 0 := by
    simp [p, hi]
  have hp_irred : Irreducible p := by
    rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    have hev : r ^ 2 + 1 = 0 := by
      simpa [p] using (Polynomial.mem_roots hp_monic.ne_zero).mp hr
    nlinarith [sq_nonneg r]
  have hmin : minpoly ℚ i = p :=
    (minpoly.eq_of_irreducible_of_monic hp_irred hp_aeval hp_monic).symm
  have hint : IsIntegral ℚ i := Algebra.IsIntegral.isIntegral i
  let L : IntermediateField ℚ K := IntermediateField.adjoin ℚ ({i} : Set K)
  have hfinL : Module.finrank ℚ L = 2 := by
    rw [IntermediateField.adjoin.finrank hint, hmin, hp_natDeg]
  have hmul := Module.finrank_mul_finrank ℚ L K
  rw [hfinL] at hmul
  exact ⟨Module.finrank L K, by omega⟩

private lemma disc_eq_and_roots_distinct {K : Type} [Field K] [CharZero K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] {e₁ e₂ e₃ : K}
    (hsplit : ∀ x : K,
      4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ = 4 * (x - e₁) * (x - e₂) * (x - e₃)) :
    e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
      E.Δ = 16 * ((e₁ - e₂) * (e₂ - e₃) * (e₃ - e₁)) ^ 2 := by
  have h0 := hsplit 0
  have h1 := hsplit 1
  have hm1 := hsplit (-1)
  have hb6 : E.b₆ = -4 * e₁ * e₂ * e₃ := by
    linear_combination h0
  have hb2 : E.b₂ = -4 * (e₁ + e₂ + e₃) := by
    have hsum : (2 : K) * E.b₂ = (2 : K) * (-4 * (e₁ + e₂ + e₃)) := by
      linear_combination h1 + hm1 - 2 * h0
    exact mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) hsum
  have hb4 : E.b₄ = 2 * (e₁ * e₂ + e₂ * e₃ + e₃ * e₁) := by
    have hdiff : (4 : K) * E.b₄ = (4 : K) * (2 * (e₁ * e₂ + e₂ * e₃ + e₃ * e₁)) := by
      linear_combination h1 - hm1
    exact mul_left_cancel₀ (by norm_num : (4 : K) ≠ 0) hdiff
  have h4b8 : 4 * E.b₈ = E.b₂ * E.b₆ - E.b₄ ^ 2 := by
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have h4Δ : 4 * E.Δ = -E.b₂ ^ 2 * (4 * E.b₈) - 32 * E.b₄ ^ 3 - 108 * E.b₆ ^ 2 +
      36 * E.b₂ * E.b₄ * E.b₆ := by
    simp only [WeierstrassCurve.Δ]
    ring
  have hΔ4 : (4 : K) * E.Δ = (4 : K) * (16 * ((e₁ - e₂) * (e₂ - e₃) * (e₃ - e₁)) ^ 2) := by
    rw [h4Δ, h4b8, hb2, hb4, hb6]
    ring
  have hΔ : E.Δ = 16 * ((e₁ - e₂) * (e₂ - e₃) * (e₃ - e₁)) ^ 2 :=
    mul_left_cancel₀ (by norm_num : (4 : K) ≠ 0) hΔ4
  have hΔ_ne : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  refine ⟨?_, ?_, ?_, hΔ⟩
  · intro heq; apply hΔ_ne; rw [hΔ, heq]; ring
  · intro heq; apply hΔ_ne; rw [hΔ, heq]; ring
  · intro heq; apply hΔ_ne; rw [hΔ, heq]; ring

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3_H1_R1.H1 := by
  intro hcore K _ _ _ E _ hi_ex he_ex x hx hdiv
  rcases hi_ex with ⟨i, hi⟩
  rcases he_ex with ⟨e₁, e₂, e₃, hsplit⟩
  have heven := even_finrank_of_sq_eq_neg_one K hi
  obtain ⟨h12, h13, h23, hΔ⟩ := disc_eq_and_roots_distinct E hsplit
  exact hcore K E heven ⟨i, hi⟩ ⟨e₁, e₂, e₃, h12, h13, h23, hΔ, hsplit⟩ x hx hdiv

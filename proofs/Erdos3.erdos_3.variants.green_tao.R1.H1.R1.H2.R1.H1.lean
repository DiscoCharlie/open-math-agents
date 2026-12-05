import OMAReductions.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R1_H2_R1

/-!
# Proof of `Erdos3.erdos_3.variants.green_tao.R1.H1.R1.H2.R1.H1`

Derives `1001 ≤ p`, `1 ≤ A.card`, and `A.card < p` from `Real.exp ((η ^ (3 * C₅))⁻¹) ≤ p`
and strict positivity of the `U³` cube sum.
-/

theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R1_H2_R1.H1 := by
  intro C₅ p _ hC₅ hp5 η hη_pos hη_le hexp A hU3
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have h1001 : 1001 ≤ p := by
    have hpow_le : η ^ (3 * C₅) ≤ (1 / 10 : ℝ) ^ 3 := by
      calc
        η ^ (3 * C₅) ≤ (1 / 10 : ℝ) ^ (3 * C₅) := pow_le_pow_left₀ hη_pos.le hη_le _
        _ ≤ (1 / 10 : ℝ) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpow_pos : 0 < η ^ (3 * C₅) := pow_pos hη_pos _
    have hinv_ge : (1000 : ℝ) ≤ (η ^ (3 * C₅))⁻¹ := by
      rw [show (1000 : ℝ) = ((1 / 10 : ℝ) ^ 3)⁻¹ by norm_num]
      exact inv_anti₀ hpow_pos hpow_le
    have hexp_ge : (1001 : ℝ) ≤ (p : ℝ) := by
      have h1 : (1001 : ℝ) ≤ Real.exp 1000 := by linarith [Real.add_one_le_exp (1000 : ℝ)]
      have h2 : Real.exp 1000 ≤ Real.exp ((η ^ (3 * C₅))⁻¹) := Real.exp_le_exp.mpr hinv_ge
      linarith
    exact_mod_cast hexp_ge
  have hpos_lhs : (0 : ℝ) < (η / 16) ^ 8 * (p : ℝ) ^ 4 := by positivity
  have hA1 : 1 ≤ A.card := by
    by_contra h0
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hA0
    have hsum0 :
        (let g : ZMod p → ℝ := fun x => (if x ∈ (∅ : Finset (ZMod p)) then (1 : ℝ) else 0) -
          ((∅ : Finset (ZMod p)).card : ℝ) / p
         ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
           g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) *
           g (x + h₃) * g (x + h₁ + h₃) * g (x + h₂ + h₃) * g (x + h₁ + h₂ + h₃)) = 0 := by
      simp
    linarith
  have hAp : A.card < p := by
    have hle : A.card ≤ p := by simpa [ZMod.card] using (Finset.card_le_univ A)
    by_contra hge
    have heq_card : A.card = Fintype.card (ZMod p) := by rw [ZMod.card]; omega
    have hAu : A = Finset.univ := Finset.eq_univ_of_card A heq_card
    subst hAu
    have hg0 : ∀ x : ZMod p,
        (if x ∈ (Finset.univ : Finset (ZMod p)) then (1 : ℝ) else 0) -
          ((Finset.univ : Finset (ZMod p)).card : ℝ) / p = 0 := fun x => by
      simp [Finset.card_univ, ZMod.card, div_self hp_pos.ne']
    have hsum0 :
        (let g : ZMod p → ℝ := fun x => (if x ∈ (Finset.univ : Finset (ZMod p)) then (1 : ℝ) else 0) -
          ((Finset.univ : Finset (ZMod p)).card : ℝ) / p
         ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
           g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) *
           g (x + h₃) * g (x + h₁ + h₃) * g (x + h₂ + h₃) * g (x + h₁ + h₂ + h₃)) = 0 := by
      dsimp only
      simp [hg0]
    linarith
  exact ⟨h1001, hA1, hAp⟩

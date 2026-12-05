import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R1_H2_R1.H1 := by
  constructor
  · intro d L ε hε0 hε1 hL
    have h2e : (2 : ℝ) ≤ 2 / ε := by
      rw [le_div_iff₀ hε0]
      linarith
    have h1e : (1 : ℝ) ≤ 2 / ε := by linarith
    have hexp : 1 ≤ 2 ^ (2 ^ (d + 4)) := Nat.one_le_pow _ 2 (by norm_num)
    have hpow : (2 : ℝ) ≤ (2 / ε) ^ (2 ^ (2 ^ (d + 4))) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 / ε) ^ 1 := pow_le_pow_left₀ (by norm_num) h2e 1
        _ ≤ (2 / ε) ^ (2 ^ (2 ^ (d + 4))) := pow_le_pow_right₀ h1e hexp
    have hL2 : (2 : ℝ) ≤ (L : ℝ) := le_trans hpow hL
    exact_mod_cast hL2
  · intro d φ θ x hθ
    dsimp only
    let φ' : Fin (d + 1) → ℝ := fun u => if u = 0 then 0 else φ u
    let c : ℂ := Complex.exp (2 * Real.pi * Complex.I * (φ 0 : ℂ))
    have hc_norm : ‖c‖ = 1 := by
      have heq : 2 * (Real.pi : ℂ) * Complex.I * (φ 0 : ℂ) = ((2 * Real.pi * φ 0 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      dsimp only [c]
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    constructor
    · rw [norm_mul, hc_norm, hθ, mul_one]
    · have hsum : (∑ u : Fin (d + 1), φ u * x ^ u.1) =
          φ 0 + ∑ u : Fin (d + 1), φ' u * x ^ u.1 := by
        have hterm : ∀ u : Fin (d + 1), φ u * x ^ u.1 =
            (if u = 0 then φ 0 else 0) + φ' u * x ^ u.1 := fun u => by
          by_cases hu : u = 0
          · subst hu; simp [φ']
          · simp [φ', hu]
        simp_rw [hterm, Finset.sum_add_distrib]
        simp
      have hexp_eq : Complex.exp (2 * Real.pi * Complex.I *
          ((∑ u : Fin (d + 1), φ u * x ^ u.1 : ℝ) : ℂ)) =
          c * Complex.exp (2 * Real.pi * Complex.I *
            ((∑ u : Fin (d + 1), φ' u * x ^ u.1 : ℝ) : ℂ)) := by
        dsimp only [c]
        rw [← Complex.exp_add, hsum]
        congr 1
        push_cast
        ring
      rw [hexp_eq, ← mul_sub, norm_mul, hc_norm, one_mul]

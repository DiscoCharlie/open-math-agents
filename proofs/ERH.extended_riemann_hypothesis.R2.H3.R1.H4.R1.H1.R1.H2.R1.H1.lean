import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H1_R1_H2_R1

theorem OMA.solution :
    OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro K _ _ hcm
  have hφ0 : Nonempty (K →+* ℂ) := ⟨(IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom⟩
  rcases hφ0 with ⟨φ₀⟩
  choose f hf using hcm
  have huniq : ∀ x y : K, (∀ φ : K →+* ℂ, φ y = star (φ x)) → y = f x := by
    intro x y hy
    apply φ₀.injective
    rw [hy φ₀, hf x φ₀]
  have hinv : ∀ x : K, f (f x) = x := fun x => by
    apply φ₀.injective
    rw [hf (f x) φ₀, hf x φ₀, star_star]
  have hadd : ∀ x y : K, f (x + y) = f x + f y := fun x y => by
    apply φ₀.injective
    rw [hf (x + y) φ₀, map_add, map_add, star_add, hf x φ₀, hf y φ₀]
  have hmul : ∀ x y : K, f (x * y) = f x * f y := fun x y => by
    apply φ₀.injective
    rw [hf (x * y) φ₀, map_mul, map_mul, star_mul', hf x φ₀, hf y φ₀]
  have hcomm : ∀ q : ℚ, f (algebraMap ℚ K q) = algebraMap ℚ K q := fun q => by
    apply φ₀.injective
    rw [hf _ φ₀]
    have hq : φ₀ (algebraMap ℚ K q) = (q : ℂ) := by
      rw [eq_ratCast, map_ratCast]
    rw [hq]
    simp
  let τ : K ≃ₐ[ℚ] K :=
    { toFun := f
      invFun := f
      left_inv := hinv
      right_inv := hinv
      map_mul' := hmul
      map_add' := hadd
      commutes' := hcomm }
  by_cases htriv : ∀ x : K, τ x = x
  · left
    intro φ x
    have hstar : star (φ x) = φ x := by
      have := hf x φ
      have hx : f x = x := htriv x
      rw [hx] at this
      exact this.symm
    exact Complex.conj_eq_iff_im.mp hstar
  · right
    push_neg at htriv
    exact ⟨τ, fun φ x => hf x φ, hinv, htriv⟩

import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R1

namespace OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R1_H2_R1

def H1 : Prop :=
  (∀ (d L : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    (2 / ε) ^ (2 ^ (2 ^ (d + 4))) ≤ (L : ℝ) → 2 ≤ L) ∧
  (∀ (d : ℕ) (φ : Fin (d + 1) → ℝ) (θ : ℂ) (x : ℝ),
    ‖θ‖ = 1 →
    let φ' : Fin (d + 1) → ℝ := fun u => if u = 0 then 0 else φ u
    let c : ℂ := Complex.exp (2 * Real.pi * Complex.I * (φ 0 : ℂ))
    ‖c * θ‖ = 1 ∧
    ‖Complex.exp (2 * Real.pi * Complex.I *
      ((∑ u : Fin (d + 1), φ u * x ^ u.1 : ℝ) : ℂ)) - c * θ‖ =
    ‖Complex.exp (2 * Real.pi * Complex.I *
      ((∑ u : Fin (d + 1), φ' u * x ^ u.1 : ℝ) : ℂ)) - θ‖)

def H2 : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
    ∀ (L : ℕ), 2 ≤ L → (2 / ε) ^ (2 ^ (2 ^ (d + 4))) ≤ (L : ℝ) →
      ∀ (φ : Fin (d + 1) → ℝ), φ 0 = 0 →
        ∃ (m : ℕ) (b r M : Fin m → ℕ),
          (∀ s, 1 ≤ r s ∧ 1 ≤ M s ∧ (L : ℝ) ^ (((2 : ℝ) ^ (2 ^ (d + 4)))⁻¹) ≤ (M s : ℝ)) ∧
          (∀ s, ∀ j ∈ Finset.Icc 1 (M s), b s + j * r s ∈ Finset.Icc 1 L) ∧
          (∀ i ∈ Finset.Icc 1 L,
            ∃! p : Σ s : Fin m, Finset.Icc 1 (M s), b p.1 + p.2.1 * r p.1 = i) ∧
          (∀ s, ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ j ∈ Finset.Icc 1 (M s),
            ‖Complex.exp (2 * Real.pi * Complex.I *
              ((∑ u : Fin (d + 1), φ u * ((b s + j * r s : ℕ) : ℝ) ^ u.1 : ℝ) : ℂ)) - θ‖ ≤ ε)

theorem main : H1 → H2 → OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R1.H2 := by
  intro h1 h2 d hd ε hε0 hε1 L hL φ
  rcases h1 with ⟨hL2, hrot⟩
  let φ' : Fin (d + 1) → ℝ := fun u => if u = 0 then 0 else φ u
  have hφ'0 : φ' 0 = 0 := by simp [φ']
  rcases h2 d hd ε hε0 hε1 L (hL2 d L ε hε0 hε1 hL) hL φ' hφ'0 with
    ⟨m, b, r, M, h1M, h2M, h3M, h4M⟩
  refine ⟨m, b, r, M, h1M, h2M, h3M, ?_⟩
  intro s
  rcases h4M s with ⟨θ, hθ, happrox⟩
  let c : ℂ := Complex.exp (2 * Real.pi * Complex.I * (φ 0 : ℂ))
  refine ⟨c * θ, (hrot d φ θ 0 hθ).1, ?_⟩
  intro j hj
  have hstep := (hrot d φ θ ((b s + j * r s : ℕ) : ℝ) hθ).2
  rw [hstep]
  exact happrox j hj

end OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R1_H2_R1

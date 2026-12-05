import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R1

/-!
# Erdős Problem 138 (upper, `R1.H2.R1.H1`): `k = 3` (`U²` linear-phase Fourier) vs `4 ≤ k` split

The parent subgoal states Gowers' local inverse theorem for `U^{k-1}` uniformly for all `3 ≤ k`.
We separate the classical `k = 3` (`U²` linear-phase Fourier inverse, where `Fin (k - 1) = Fin 2`
and the phase is linear) from the genuine higher-order `4 ≤ k` Gowers inverse theorem (`U^{k-1}`),
discharging `k = 3 ∨ 4 ≤ k` and `0 < N` in `H1`.
-/

namespace OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R1_H1_R1

/-- Split of `3 ≤ k` into `k = 3` (linear Fourier `U²`) and `4 ≤ k` (higher-order `U^{k-1}`). -/
def H1 : Prop :=
  ∀ k N : ℕ, 3 ≤ k → 2 ^ (2 ^ (2 ^ (2 ^ (k + 8)))) ≤ N →
    0 < N ∧ (k = 3 ∨ 4 ≤ k)

/-- Linear-phase (`k = 3`, `U²` Fourier) case of Gowers' local inverse theorem. -/
def H2 : Prop :=
  ∀ (k N P : ℕ) [NeZero P], k = 3 → 2 ^ (2 ^ (2 ^ (2 ^ (k + 8)))) ≤ N →
    P.Prime → 2 * N < P → P ≤ 4 * N →
    ∀ (f : ZMod P → ℝ), (∀ x, |f x| ≤ 1) →
      (1 / (256 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k)) ^ (2 ^ (k - 1)) ≤
        ((P : ℝ) ^ k)⁻¹ * ∑ x : ZMod P, ∑ h : Fin (k - 1) → ZMod P,
          ∏ ω : Fin (k - 1) → Bool,
            f (x + ∑ i : Fin (k - 1), if ω i then h i else 0) →
      let η : ℝ := ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k + 7))))⁻¹
      let η₁ : ℝ := ((2 : ℝ) ^ (2 ^ (2 ^ (k + 7))))⁻¹
      ∃ (m : ℕ) (a d L : Fin m → ℕ) (φ : Fin m → Fin (k - 1) → ℝ),
        (∀ t, 1 ≤ d t ∧ 1 ≤ L t ∧ (N : ℝ) ^ η₁ ≤ (L t : ℝ)) ∧
        (∀ t, ∀ i ∈ Finset.Icc 1 (L t), a t + i * d t ∈ Finset.Icc 1 N) ∧
        (∀ x ∈ Finset.Icc 1 N,
          ∃! p : Σ t : Fin m, Finset.Icc 1 (L t), a p.1 + p.2.1 * d p.1 = x) ∧
        4 * η * (N : ℝ) ≤ ∑ t : Fin m,
          ‖∑ i ∈ Finset.Icc 1 (L t), (f ((a t + i * d t : ℕ) : ZMod P) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((∑ u : Fin (k - 1), φ t u * (i : ℝ) ^ u.1 : ℝ) : ℂ))‖

/-- Higher-order (`4 ≤ k`, `U^{k-1}`) case of Gowers' local inverse theorem. -/
def H3 : Prop :=
  ∀ (k N P : ℕ) [NeZero P], 4 ≤ k → 2 ^ (2 ^ (2 ^ (2 ^ (k + 8)))) ≤ N →
    P.Prime → 2 * N < P → P ≤ 4 * N →
    ∀ (f : ZMod P → ℝ), (∀ x, |f x| ≤ 1) →
      (1 / (256 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k)) ^ (2 ^ (k - 1)) ≤
        ((P : ℝ) ^ k)⁻¹ * ∑ x : ZMod P, ∑ h : Fin (k - 1) → ZMod P,
          ∏ ω : Fin (k - 1) → Bool,
            f (x + ∑ i : Fin (k - 1), if ω i then h i else 0) →
      let η : ℝ := ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k + 7))))⁻¹
      let η₁ : ℝ := ((2 : ℝ) ^ (2 ^ (2 ^ (k + 7))))⁻¹
      ∃ (m : ℕ) (a d L : Fin m → ℕ) (φ : Fin m → Fin (k - 1) → ℝ),
        (∀ t, 1 ≤ d t ∧ 1 ≤ L t ∧ (N : ℝ) ^ η₁ ≤ (L t : ℝ)) ∧
        (∀ t, ∀ i ∈ Finset.Icc 1 (L t), a t + i * d t ∈ Finset.Icc 1 N) ∧
        (∀ x ∈ Finset.Icc 1 N,
          ∃! p : Σ t : Fin m, Finset.Icc 1 (L t), a p.1 + p.2.1 * d p.1 = x) ∧
        4 * η * (N : ℝ) ≤ ∑ t : Fin m,
          ‖∑ i ∈ Finset.Icc 1 (L t), (f ((a t + i * d t : ℕ) : ZMod P) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((∑ u : Fin (k - 1), φ t u * (i : ℝ) ^ u.1 : ℝ) : ℂ))‖

theorem main : H1 → H2 → H3 → OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R1.H1 := by
  intro h1 h2 h3 k N P _ hk hN hP h2N hP4 f hf hU
  obtain ⟨_, hsplit⟩ := h1 k N hk hN
  rcases hsplit with hk3 | hk4
  · exact h2 k N P hk3 hN hP h2N hP4 f hf hU
  · exact h3 k N P hk4 hN hP h2N hP4 f hf hU

end OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R1_H1_R1

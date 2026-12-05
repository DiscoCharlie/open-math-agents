import OMAReductions.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R1_H2_R1

namespace OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (m L : ℕ) (u v : Fin L → ℕ)
    (A0 A1 A2 A3 : ∀ l : Fin L, Fin (2 ^ m) → Fin (2 ^ u l) → Fin (2 ^ v l) → ℂ),
    (∀ x : Fin 4 → Fin (2 ^ m), (if x 0 = x 2 ∧ x 1 = x 3 then (1 : ℂ) else 0) =
      ∑ l : Fin L, ∑ a : Fin (2 ^ u l), ∑ b : Fin (2 ^ u l), ∑ c : Fin (2 ^ v l), ∑ d : Fin (2 ^ v l),
        A0 l (x 0) a c * A1 l (x 1) a d * A2 l (x 2) b d * A3 l (x 3) b c) →
    0 < L

def H2 : Prop :=
  (∀ σ : ℝ, 0 < σ → ∃ (m L : ℕ), 0 < m ∧ 0 < L ∧ (L : ℝ) ≤ (2 : ℝ) ^ (σ * m) ∧
    ∃ (u v : Fin L → ℕ), (∀ l, u l + v l = m) ∧
    ∃ (A0 A1 A2 A3 : ∀ l : Fin L, Fin (2 ^ m) → Fin (2 ^ u l) → Fin (2 ^ v l) → ℂ),
    ∀ x : Fin 4 → Fin (2 ^ m), (if x 0 = x 2 ∧ x 1 = x 3 then (1 : ℂ) else 0) =
      ∑ l : Fin L, ∑ a : Fin (2 ^ u l), ∑ b : Fin (2 ^ u l), ∑ c : Fin (2 ^ v l), ∑ d : Fin (2 ^ v l),
        A0 l (x 0) a c * A1 l (x 1) a d * A2 l (x 2) b d * A3 l (x 3) b c) →
  ∀ a : ℕ, 2 ≤ a → ∃ (cost : ℕ → ℕ → ℝ) (pinC gateC widthC : ℝ),
    0 ≤ pinC ∧ 0 ≤ gateC ∧ 0 ≤ widthC ∧
    (∀ w : ℕ, 0 < w → cost 1 w ≤ (2 : ℝ) ^ (gateC * (w + Real.log 2))) ∧
    (∀ n w : ℕ, 1 < n → 0 < w → ∃ w' : ℕ, 0 < w' ∧ (w' : ℝ) ≤ 10 * w + widthC * Real.log (2 * n) ∧
      cost n w ≤ (2 : ℝ) ^ (gateC * (w + Real.log (2 * n))) + cost (max 1 (n / a)) w') ∧
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (m k : ℕ) (E : Fin m → Fin k → Bool), m + k = N →
      ∃ W : ℕ, 0 < W ∧ (W : ℝ) ≤ widthC * Real.log (2 * ((m * k + 2 * N : ℕ) : ℝ)) ∧
      let R := MvPolynomial ((Fin m ⊕ Fin k) × Bool) ℂ; ∃ (s : ℕ) (g : Fin s → R),
      (s : ℝ) ≤ (2 : ℝ) ^ (pinC * Real.log (2 * ((m * k + 2 * N : ℕ) : ℝ))) + cost (m * k + 2 * N) W ∧
      (∀ i, ∃ p q : R, (p.totalDegree ≤ 1 ∨ ∃ j < i, p = g j) ∧ (q.totalDegree ≤ 1 ∨ ∃ j < i, q = g j) ∧ (g i = p + q ∨ g i = p * q)) ∧
      ∃ i, MvPolynomial.homogeneousComponent N (g i) = ∑ b : (Fin m → Bool) × (Fin k → Bool), if ∀ x y, E x y = true → b.1 x = true → b.2 y ≠ true
        then (∏ x, (MvPolynomial.X (Sum.inl x, b.1 x) : R)) * ∏ y, MvPolynomial.X (Sum.inr y, b.2 y) else 0

theorem main : H1 → H2 → OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 hhyp
  apply h2
  intro σ hσ
  rcases hhyp σ hσ with ⟨m, L, hm, hL, u, v, huv, A0, A1, A2, A3, hx⟩
  exact ⟨m, L, hm, h1 m L u v A0 A1 A2 A3 hx, hL, u, v, huv, A0, A1, A2, A3, hx⟩

end OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

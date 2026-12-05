import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R2

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R2_H1_R1

def H1 : Prop :=
  ∀ (N P : ℕ) [NeZero P] (A : Finset ℕ), 0 < N → 2 * N < P → A ⊆ Icc 1 N →
    let δ : ℝ := (A.card : ℝ) / N
    let f (x : ZMod P) : ℝ :=
      (if x.val ∈ A then 1 else 0) - δ * (if x.val ∈ Icc 1 N then 1 else 0)
    (∀ x : ZMod P, |f x| ≤ 1) ∧ ∑ x : ZMod P, f x = 0

def H2 : Prop :=
  ∀ (k N P : ℕ) [NeZero P], 4 ≤ k → 2 ^ (2 ^ (2 ^ (2 ^ (k+8)))) ≤ N →
    P.Prime → 2*N < P → P ≤ 4*N → ∀ A : Finset ℕ, A ⊆ Icc 1 N → N ≤ 2*A.card →
    let δ : ℝ := (A.card : ℝ) / N
    let f (x : ZMod P) : ℝ := (if x.val ∈ A then 1 else 0) - δ * (if x.val ∈ Icc 1 N then 1 else 0)
    let D (t : Fin (k-3) → ZMod P) (x : ZMod P) :=
      ∏ w : Fin (k-3) → Bool, f (x + ∑ j, if w j then t j else 0)
    let τ : ℝ := (1 / (256 * (k : ℝ)^2 * (2 : ℝ)^k)) ^ (2 ^ (k-1))
    let η : ℝ := ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k+7))))⁻¹
    let η₁ : ℝ := ((2 : ℝ) ^ (2 ^ (2 ^ (k+7))))⁻¹
    (∀ x : ZMod P, |f x| ≤ 1) →
    (∑ x : ZMod P, f x = 0) →
    τ/2 * (Fintype.card (Fin (k-3) → ZMod P) : ℝ) ≤
      ((univ.filter (fun t : Fin (k-3) → ZMod P => ∃ ξ : ZMod P,
          τ/2 ≤ ‖ZMod.dft (fun x => (D t x : ℂ)) ξ / (P : ℂ)‖^2)).card : ℝ) →
    ∃ (m : ℕ) (a d L : Fin m → ℕ) (φ : Fin m → Fin (k-1) → ℝ),
      (∀ t, 1 ≤ d t ∧ 1 ≤ L t ∧ (N : ℝ)^η₁ ≤ (L t : ℝ)) ∧
      (∀ t, ∀ i ∈ range (L t), a t + i * d t ∈ Icc 1 N) ∧
      (∀ x ∈ Icc 1 N, ∃! p : Σ t : Fin m, range (L t), a p.1 + p.2.1 * d p.1 = x) ∧
      8 * η * N ≤ ∑ t : Fin m, ‖∑ i ∈ range (L t), (f ((a t + i * d t : ℕ) : ZMod P) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((∑ u : Fin (k-1), φ t u * (i : ℝ) ^ u.1 : ℝ) : ℂ))‖

theorem main : H1 → H2 → OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R2.H1 := by
  intro h1 h2
  intro k N P _ hk hN hP hPN1 hPN2 A hA hcard
  dsimp only
  intro hU
  have hNpos : 0 < N := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hN
  rcases h1 N P A hNpos hPN1 hA with ⟨hbd, hsum⟩
  exact h2 k N P hk hN hP hPN1 hPN2 A hA hcard hbd hsum hU

end OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R2_H1_R1

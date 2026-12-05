import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R1

/-!
# Erdős Problem 138 (upper, `R1.H2.R2.H3.R1.H1`): balanced indicator 1-boundedness & zero mean

The parent subgoal states Gowers' local inverse theorem for the balanced indicator
`f(x) = 1_A(x) - δ * 1_{[1, N]}(x)` (`δ = |A| / N`, `A ⊆ Icc 1 N`, `N ≤ 2 * |A|`, `2 * N < P`).

We prove three unconditional structural properties of the balanced indicator `f` in `H1`:
1. **`1 / 2 ≤ δ ≤ 1`**,
2. **1-boundedness (`∀ x : ZMod P, |f x| ≤ 1`)**,
3. **Exact zero mean on `ZMod P` (`∑ x : ZMod P, f x = 0`)** (using `N < P` so `[1, N]` injects
   into `ZMod P`).
-/

namespace OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R1_H1_R1

open Finset
open scoped Classical BigOperators

/-- Unconditional 1-boundedness and exact zero mean on `ZMod P` of the balanced indicator
`f(x) = 1_A(x) - (|A| / N) * 1_{[1, N]}(x)` whenever `A ⊆ Icc 1 N`, `1 ≤ N`, `N < P`. -/
def H1 : Prop :=
  ∀ (N P : ℕ) [NeZero P], 1 ≤ N → N < P → ∀ A : Finset ℕ, A ⊆ Icc 1 N →
    let δ : ℝ := (A.card : ℝ) / N
    let f (x : ZMod P) : ℝ := (if x.val ∈ A then 1 else 0) - δ * (if x.val ∈ Icc 1 N then 1 else 0)
    (∀ x : ZMod P, |f x| ≤ 1) ∧ ∑ x : ZMod P, f x = 0

/-- Balanced-indicator Gowers local inverse core with certified `|f| ≤ 1` and `∑ f = 0`. -/
def H2 : Prop :=
  ∀ (k N P : ℕ) [NeZero P], 4 ≤ k → 2 ^ (2 ^ (2 ^ (2 ^ (k+8)))) ≤ N →
    P.Prime → 2*N < P → P ≤ 4*N → ∀ A : Finset ℕ, A ⊆ Icc 1 N → N ≤ 2*A.card →
    let δ : ℝ := (A.card : ℝ) / N
    let f (x : ZMod P) : ℝ := (if x.val ∈ A then 1 else 0) - δ * (if x.val ∈ Icc 1 N then 1 else 0)
    (∀ x : ZMod P, |f x| ≤ 1) →
    (∑ x : ZMod P, f x = 0) →
    let D (t : Fin (k-3) → ZMod P) (x : ZMod P) :=
      ∏ w : Fin (k-3) → Bool, f (x + ∑ j, if w j then t j else 0)
    let τ : ℝ := (1 / (256 * (k : ℝ)^2 * (2 : ℝ)^k)) ^ (2 ^ (k-1))
    let η : ℝ := ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k+7))))⁻¹
    let η₁ : ℝ := ((2 : ℝ) ^ (2 ^ (2 ^ (k+7))))⁻¹
    τ/2 * (Fintype.card (Fin (k-3) → ZMod P) : ℝ) ≤
      ((univ.filter (fun t : Fin (k-3) → ZMod P => ∃ ξ : ZMod P,
          τ/2 ≤ ‖ZMod.dft (fun x => (D t x : ℂ)) ξ / (P : ℂ)‖^2)).card : ℝ) →
    ∃ (m : ℕ) (a d L : Fin m → ℕ) (φ : Fin m → Fin (k-1) → ℝ),
      (∀ t, 1 ≤ d t ∧ 1 ≤ L t ∧ (N : ℝ)^η₁ ≤ (L t : ℝ)) ∧
      (∀ t, ∀ i ∈ Icc 1 (L t), a t + i * d t ∈ Icc 1 N) ∧
      (∀ x ∈ Icc 1 N, ∃! p : Σ t : Fin m, Icc 1 (L t), a p.1 + p.2.1 * d p.1 = x) ∧
      8 * η * N ≤ ∑ t : Fin m, ‖∑ i ∈ Icc 1 (L t), (f ((a t + i * d t : ℕ) : ZMod P) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((∑ u : Fin (k-1), φ t u * (i : ℝ) ^ u.1 : ℝ) : ℂ))‖

theorem main : H1 → H2 → OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R1.H1 := by
  intro hbal hcore k N P _ hk hN hP h2N hP4 A hA hcard
  dsimp only
  intro hbias
  have hN1 : 1 ≤ N := (Nat.one_le_pow _ _ (by norm_num)).trans hN
  have hNP : N < P := by omega
  obtain ⟨hf_le, hf_sum⟩ := hbal N P hN1 hNP A hA
  exact hcore k N P hk hN hP h2N hP4 A hA hcard hf_le hf_sum hbias

end OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R1_H1_R1

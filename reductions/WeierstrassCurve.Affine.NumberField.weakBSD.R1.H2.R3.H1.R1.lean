import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3

/-!
# Weak BSD over Number Fields (`R1.H2.R3.H1`): 2-torsion discriminant separation & even degree

The parent subgoal asks that for every elliptic curve `E` over a number field `K` containing `i`
(`i ^ 2 = -1`) and splitting the 2-division cubic `4 x³ + b₂ x² + 2 b₄ x + b₆ = 4 (x - e₁)(x - e₂)(x - e₃)`,
every infinitely 2-divisible element of `Ш(E/K)[2]` is zero.

We establish two unconditional algebraic facts from these hypotheses:
1. **Even field degree (`Even (Module.finrank ℚ K)`)**: since `-1` is not a square in `ℚ`, `ℚ(i) ⊆ K`
   is a quadratic subfield, so `2 ∣ [K : ℚ]`.
2. **Exact cubic-root discriminant identity & distinctness of 2-torsion abscissas**:
   matching coefficients in `CharZero K` yields `E.Δ = 16 * ((e₁ - e₂) * (e₂ - e₃) * (e₃ - e₁)) ^ 2`,
   whence `E.IsElliptic` (`E.Δ ≠ 0`) forces `e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3_H1_R1

/-- Bridge: injecting `Even [K : ℚ]` and pairwise distinct 2-torsion abscissas into the parent core. -/
def H1 : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
      (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      Even (Module.finrank ℚ K) →
      (∃ i : K, i ^ 2 = -1) →
      (∃ e₁ e₂ e₃ : K, e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
        E.Δ = 16 * ((e₁ - e₂) * (e₂ - e₃) * (e₃ - e₁)) ^ 2 ∧
        ∀ x : K,
          4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ = 4 * (x - e₁) * (x - e₂) * (x - e₃)) →
      ∀ x : E.tateShafarevich,
        2 • x = 0 → (∀ j : ℕ, ∃ y : E.tateShafarevich, 2 ^ j • y = x) → x = 0) →
    ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
      (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      (∃ i : K, i ^ 2 = -1) →
      (∃ e₁ e₂ e₃ : K, ∀ x : K,
        4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ = 4 * (x - e₁) * (x - e₂) * (x - e₃)) →
      ∀ x : E.tateShafarevich,
        2 • x = 0 → (∀ j : ℕ, ∃ y : E.tateShafarevich, 2 ^ j • y = x) → x = 0

/-- 2-divisibility triviality core on `Ш(E/K)[2]` with certified `Even [K : ℚ]` and distinct
2-torsion roots `e₁, e₂, e₃` satisfying `E.Δ = 16 * ((e₁ - e₂)(e₂ - e₃)(e₃ - e₁)) ^ 2`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Even (Module.finrank ℚ K) →
    (∃ i : K, i ^ 2 = -1) →
    (∃ e₁ e₂ e₃ : K, e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
      E.Δ = 16 * ((e₁ - e₂) * (e₂ - e₃) * (e₃ - e₁)) ^ 2 ∧
      ∀ x : K,
        4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ = 4 * (x - e₁) * (x - e₂) * (x - e₃)) →
    ∀ x : E.tateShafarevich,
      2 • x = 0 → (∀ j : ℕ, ∃ y : E.tateShafarevich, 2 ^ j • y = x) → x = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3_H1_R1

import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1
import Mathlib

/-!
# Integer Discrepancy Cross-Multiplication & Quadratic Lower Bound (`P_eq_BPP.R1.H1.R1.H2.R1.H2.R1`)

We deepen `OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1.H2` (PRG derandomization for
randomness polynomials `p` of degree `≥ 2`) by eliminating rational division and absolute values
in favor of exact natural-number cross-multiplied inequalities:

1. **Exact Integer Discrepancy Equivalence & Quadratic Polynomial Bound (`H1`)**:
   - For all `a b c d : ℕ` with `0 < b` and `0 < d`,
     `|(a : ℚ) / (b : ℚ) - (c : ℚ) / (d : ℚ)| < (1 : ℚ) / 6 ↔ (6 * a * d < 6 * c * b + b * d ∧ 6 * c * b < 6 * a * d + b * d)`;
   - Every `p : Polynomial ℕ` with `2 ≤ p.natDegree` satisfies `∀ n : ℕ, 1 ≤ n → n ^ 2 ≤ p.eval n`.
2. **Pure-Integer PRG Discrepancy Core (`H2`)**: reformulates the `1 / 6` PRG fooling error
   entirely as two natural-number inequalities without `ℚ`, division, or absolute values.
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1

/-- Exact integer cross-multiplication equivalence for rational `1 / 6` discrepancy and quadratic
evaluation lower bound for polynomials of degree `≥ 2` over `ℕ`. -/
def H1 : Prop :=
  (∀ a b c d : ℕ, 0 < b → 0 < d →
    (|(a : ℚ) / (b : ℚ) - (c : ℚ) / (d : ℚ)| < (1 : ℚ) / 6 ↔
      (6 * a * d < 6 * c * b + b * d ∧ 6 * c * b < 6 * a * d + b * d))) ∧
  (∀ p : Polynomial ℕ, 2 ≤ p.natDegree → ∀ n : ℕ, 1 ≤ n → n ^ 2 ≤ p.eval n)

/-- Pure-integer PRG fooling core for randomness polynomials of degree `≥ 2`. -/
def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    2 ≤ p.natDegree →
    (∀ n : ℕ, 1 ≤ n → n ^ 2 ≤ p.eval n) →
    ComplexityTheory.IsPolyTime R →
    ∃ (q : Polynomial ℕ) (G : (List Bool × ℕ) → List Bool),
      ComplexityTheory.IsPolyTime G ∧
      ∀ x : List Bool,
        0 < q.eval x.length ∧
        (∀ i < q.eval x.length,
          (G (List.replicate x.length false, i)).length = p.eval x.length) ∧
        let A := ((Finset.range (q.eval x.length)).filter
          fun i => R (x, G (List.replicate x.length false, i)) = true).card
        let B := (Finset.univ.filter
          fun r : Fin (p.eval x.length) → Bool => R (x, List.ofFn r) = true).card
        6 * A * 2 ^ (p.eval x.length) < 6 * B * q.eval x.length + q.eval x.length * 2 ^ (p.eval x.length) ∧
        6 * B * q.eval x.length < 6 * A * 2 ^ (p.eval x.length) + q.eval x.length * 2 ^ (p.eval x.length)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨hiff, hquad⟩ h2 p R hdeg hR
  obtain ⟨q, G, hG, hprop⟩ := h2 p R hdeg (hquad p hdeg) hR
  refine ⟨q, G, hG, fun x => ?_⟩
  obtain ⟨hqpos, hlen, h1, h2'⟩ := hprop x
  refine ⟨hqpos, hlen, ?_⟩
  have hpow : 0 < 2 ^ (p.eval x.length) := by positivity
  have hrat := (hiff _ (q.eval x.length) _ (2 ^ (p.eval x.length)) hqpos hpow).mpr ⟨h1, h2'⟩
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hrat

end OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1

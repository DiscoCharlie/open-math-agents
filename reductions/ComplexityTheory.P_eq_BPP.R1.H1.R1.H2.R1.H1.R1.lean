import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1

/-!
# `P = BPP` (`R1.H1.R1.H2.R1.H1`): explicit linear-length `a * n + b` & integer-discrepancy core

The parent subgoal asks that for every degree-1 polynomial `p : Polynomial ℕ` and polynomial-time
predicate `R`, there exists a polynomial-time generator `G` fooling `R` within rational discrepancy
`< 1 / 6` at randomness length `p.eval x.length`.

We make two exact simplifications:
1. **Polynomial elimination**: every `p : Polynomial ℕ` with `p.natDegree = 1` satisfies
   `p.eval n = a * n + b` with `a = p.coeff 1 ≥ 1` and `b = p.coeff 0`.
2. **Exact integer cross-multiplication**: eliminates `ℚ`, division, and `|·|` completely via
   `6 * (A * 2 ^ L) < 6 * (B * Q) + Q * 2 ^ L` and `6 * (B * Q) < 6 * (A * 2 ^ L) + Q * 2 ^ L`.
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H1_R1

/-- Bridge: linear-length integer-discrepancy PRG fooling implies the parent degree-1 rational core. -/
def H1 : Prop :=
  (∀ (a b : ℕ) (R : (List Bool × List Bool) → Bool),
      1 ≤ a →
      ComplexityTheory.IsPolyTime R →
      ∃ (q : Polynomial ℕ) (G : (List Bool × ℕ) → List Bool),
        ComplexityTheory.IsPolyTime G ∧
        ∀ x : List Bool,
          let L := a * x.length + b
          let Q := q.eval x.length
          let A := ((Finset.range Q).filter
            fun i => R (x, G (List.replicate x.length false, i)) = true).card
          let B := (Finset.univ.filter
            fun r : Fin L → Bool => R (x, List.ofFn r) = true).card
          0 < Q ∧
          (∀ i < Q, (G (List.replicate x.length false, i)).length = L) ∧
          6 * (A * 2 ^ L) < 6 * (B * Q) + Q * 2 ^ L ∧
          6 * (B * Q) < 6 * (A * 2 ^ L) + Q * 2 ^ L) →
    ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
      p.natDegree = 1 →
      ComplexityTheory.IsPolyTime R →
      ∃ (q : Polynomial ℕ) (G : (List Bool × ℕ) → List Bool),
        ComplexityTheory.IsPolyTime G ∧
        ∀ x : List Bool,
          0 < q.eval x.length ∧
          (∀ i < q.eval x.length,
            (G (List.replicate x.length false, i)).length = p.eval x.length) ∧
          |(((Finset.range (q.eval x.length)).filter
              fun i => R (x, G (List.replicate x.length false, i)) = true).card : ℚ) /
              ((q.eval x.length : ℕ) : ℚ) -
           ((Finset.univ.filter
              fun r : Fin (p.eval x.length) → Bool => R (x, List.ofFn r) = true).card : ℚ) /
              (2 : ℚ) ^ (p.eval x.length)| < (1 : ℚ) / 6

/-- Explicit linear-length pure-`ℕ` discrepancy PRG core for `P = BPP`. -/
def H2 : Prop :=
  ∀ (a b : ℕ) (R : (List Bool × List Bool) → Bool),
    1 ≤ a →
    ComplexityTheory.IsPolyTime R →
    ∃ (q : Polynomial ℕ) (G : (List Bool × ℕ) → List Bool),
      ComplexityTheory.IsPolyTime G ∧
      ∀ x : List Bool,
        let L := a * x.length + b
        let Q := q.eval x.length
        let A := ((Finset.range Q).filter
          fun i => R (x, G (List.replicate x.length false, i)) = true).card
        let B := (Finset.univ.filter
          fun r : Fin L → Bool => R (x, List.ofFn r) = true).card
        0 < Q ∧
        (∀ i < Q, (G (List.replicate x.length false, i)).length = L) ∧
        6 * (A * 2 ^ L) < 6 * (B * Q) + Q * 2 ^ L ∧
        6 * (B * Q) < 6 * (A * 2 ^ L) + Q * 2 ^ L

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1.H1 := fun h1 h2 => h1 h2

end OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H1_R1

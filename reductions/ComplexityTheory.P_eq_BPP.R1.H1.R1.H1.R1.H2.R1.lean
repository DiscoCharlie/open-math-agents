import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H1_R1
import Mathlib

/-!
# Exact Binary Enumeration Zero-Discrepancy Reduction (`P_eq_BPP.R1.H1.R1.H1.R1.H2.R1`)

We deepen `OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H1_R1.H2` (PRG fooling for positive constant
randomness `p.natDegree = 0 ∧ 0 < p.eval 0`) by proving that exhaustive binary bit-enumeration
over `range (2 ^ c)` achieves **identically zero** PRG discrepancy:

1. **Constant-Polynomial Evaluation & Exhaustive Binary Enumeration Bijection (`H1`)**:
   - Whenever `p.natDegree = 0`, `∀ n : ℕ, p.eval n = p.eval 0`;
   - For any `c : ℕ` and any predicate `P : List Bool → Bool`, the map
     `i ↦ List.ofFn (fun j : Fin c => i.testBit j.val)` establishes an exact bijection between
     `Finset.range (2 ^ c)` and `Fin c → Bool`, so
     `((Finset.range (2 ^ c)).filter (fun i => P (List.ofFn fun j : Fin c => i.testBit j.val) = true)).card = (Finset.univ.filter (fun r : Fin c → Bool => P (List.ofFn r) = true)).card`,
     yielding discrepancy `0 < (1 : ℚ) / 6`.
2. **Pure Bit-Extraction Polytime Core (`H2`)**: eliminates `p`, `R`, `q`, `ℚ`, and all
   probability estimates completely, reducing the entire frontier to showing that fixed-width
   `c`-bit extraction `fun p : List Bool × ℕ => List.ofFn (fun j : Fin c => p.2.testBit j.val)`
   is in `ComplexityTheory.IsPolyTime`.
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H1_R1_H2_R1

/-- Constant-polynomial evaluation and exact cardinality equality between exhaustive binary
enumeration over `range (2 ^ c)` and the uniform hypercube `Fin c → Bool`. -/
def H1 : Prop :=
  (∀ p : Polynomial ℕ, p.natDegree = 0 → ∀ n : ℕ, p.eval n = p.eval 0) ∧
  (∀ (c : ℕ) (P : List Bool → Bool),
    ((Finset.range (2 ^ c)).filter
      (fun i => P (List.ofFn fun j : Fin c => i.testBit j.val) = true)).card =
    (Finset.univ.filter (fun r : Fin c → Bool => P (List.ofFn r) = true)).card)

/-- Pure `IsPolyTime` core for fixed-width `c`-bit extraction `i ↦ List.ofFn (i.testBit ·)`. -/
def H2 : Prop :=
  ∀ c : ℕ, 0 < c →
    ComplexityTheory.IsPolyTime
      (fun p : List Bool × ℕ => List.ofFn (fun j : Fin c => p.2.testBit j.val))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨hconst, hbij⟩ h2 p R hdeg hpos _hR
  let c := p.eval 0
  refine ⟨Polynomial.C (2 ^ c), fun z => List.ofFn (fun j : Fin c => z.2.testBit j.val),
    h2 c hpos, fun x => ?_⟩
  have hpx : p.eval x.length = c := hconst p hdeg x.length
  have hq : (Polynomial.C (2 ^ c)).eval x.length = 2 ^ c := Polynomial.eval_C
  rw [hq, hpx]
  refine ⟨by positivity, fun i _ => by simp, ?_⟩
  rw [hbij c (fun w => R (x, w))]
  simp only [Nat.cast_pow, Nat.cast_ofNat, sub_self, abs_zero]
  norm_num

end OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H1_R1_H2_R1

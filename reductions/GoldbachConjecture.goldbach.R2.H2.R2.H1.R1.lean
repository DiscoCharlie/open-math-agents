import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R2

open Finset
open scoped Classical

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R2_H1_R1

def H1 : Prop :=
  ∀ (n D : ℕ), Even n →
    let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)
    (∑ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d n),
      (-(w d) * ((n : ℝ) / (Nat.totient d : ℝ)) - max 0 (-(w d)) * Real.log (n : ℝ))) =
    ∑ d ∈ (Icc 3 D).filter (fun d => Nat.Coprime d n ∧ Squarefree d),
      (-(w d) * ((n : ℝ) / (Nat.totient d : ℝ)) - max 0 (-(w d)) * Real.log (n : ℝ))

def H2 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    let S := (Icc 3 D).filter (fun d => Nat.Coprime d n ∧ Squarefree d)
    let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)
    (n : ℝ) < ∑ d ∈ S, (-(w d) * ((n : ℝ) / (Nat.totient d : ℝ)) -
      max 0 (-(w d)) * Real.log (n : ℝ))

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R2.H1 := by
  intro h1 h2 n hn hev
  dsimp only
  have heq := h1 n (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))) hev
  dsimp only at heq
  rw [heq]
  exact h2 n hn hev

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R2_H1_R1

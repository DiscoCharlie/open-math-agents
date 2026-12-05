import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1

open Finset
open scoped Classical

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (n D : ℕ) (f : ℕ → ℝ), Even n →
    (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n),
      |(ArithmeticFunction.moebius d : ℝ)| * f d) =
    ∑ d ∈ (Icc 3 D).filter (fun d => d.Coprime n ∧ Squarefree d), f d

def H2 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    let θ : ℝ := ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)
    (∑ d ∈ (Icc 3 D).filter (fun d => d.Coprime n ∧ Squarefree d),
      Real.log (d : ℝ) *
        |(∑ p ∈ (Icc 1 n).filter (fun p => Nat.Prime p ∧ d ∣ n - p), Real.log (p : ℝ)) -
         θ / (Nat.totient d : ℝ)|) ≤ (n : ℝ) / 8

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hn hev
  dsimp only
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let θ : ℝ := ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)
  let f : ℕ → ℝ := fun d =>
    Real.log (d : ℝ) *
      |(∑ p ∈ (Icc 1 n).filter (fun p => Nat.Prime p ∧ d ∣ n - p), Real.log (p : ℝ)) -
       θ / (Nat.totient d : ℝ)|
  have heq : (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n),
      |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) *
        |(∑ p ∈ (Icc 1 n).filter (fun p => Nat.Prime p ∧ d ∣ n - p), Real.log (p : ℝ)) -
         θ / (Nat.totient d : ℝ)|) =
      ∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n), |(ArithmeticFunction.moebius d : ℝ)| * f d := by
    apply Finset.sum_congr rfl
    intro d _
    dsimp only [f]
    ring
  rw [heq, h1 n D f hev]
  exact h2 n hn hev

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H1_R1

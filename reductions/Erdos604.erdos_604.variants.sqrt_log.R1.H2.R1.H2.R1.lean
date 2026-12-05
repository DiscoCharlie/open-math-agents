import OMAReductions.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1
import Mathlib

/-!
# Double Cauchy–Schwarz Integer Pinned-Energy Reduction (`Erdos604.sqrt_log.R1.H2.R1.H2.R1`)

We deepen `OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1.H2` (the rich-circle algebraic-integer
core of Erdős Problem 604) via a **pure natural-number double Cauchy–Schwarz inequality** relating
the total pinned distinct-distance sum `S_pin(B) = ∑ x ∈ B, ((B.erase x).image (dist · x)).card`
to the pinned isosceles-triple energy
`E_pin(B) = ∑ x ∈ B, ((B.erase x ×ˢ B.erase x).filter (fun p => dist p.1 x = dist p.2 x)).card`:

1. **Integer Double Cauchy–Schwarz Pinned-Energy Bound (`H1`)**: for every `B : Finset ℝ²` with
   `B.card = n`:
   `n ^ 2 * (n - 1) ^ 2 ≤ S_pin(B) * E_pin(B)`
   (combining fiberwise Cauchy–Schwarz `(n - 1) ^ 2 ≤ d_x * E_x` at each pin `x ∈ B` with
   global Cauchy–Schwarz `(∑_x √(d_x * E_x)) ^ 2 ≤ (∑_x d_x) * (∑_x E_x)`).
2. **Integer Pinned-Energy Core (`H2`)**: reduces the sum-of-pinned-distances lower bound
   `n ^ 4 ≤ A * (Nat.log 2 n + 1) * S_pin(B) ^ 2` directly to the pure natural-number energy
   upper bound `E_pin(B) ^ 2 ≤ K * n ^ 4 * (Nat.log 2 n + 1)`.
-/

namespace OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1_H2_R1

open Filter Finset
open scoped EuclideanGeometry Classical

/-- Double Cauchy–Schwarz inequality `n ^ 2 * (n - 1) ^ 2 ≤ S_pin(B) * E_pin(B)` in `ℕ`. -/
def H1 : Prop :=
  ∀ B : Finset ℝ²,
    B.card ^ 2 * (B.card - 1) ^ 2 ≤
      (∑ x ∈ B, ((B.erase x).image (fun y => dist y x)).card) *
      (∑ x ∈ B, ((B.erase x ×ˢ B.erase x).filter (fun p => dist p.1 x = dist p.2 x)).card)

/-- Integer pinned isosceles-energy upper bound core `E_pin(B) ^ 2 ≤ K * n ^ 4 * (Nat.log 2 n + 1)`. -/
def H2 : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ B : Finset ℝ², B.card = n →
    (∀ b ∈ B, ∀ i : Fin 2, IsIntegral ℤ (b i)) →
    (∀ x ∈ B, 2 * ((B.erase x).filter (fun y =>
      2 * ((B.erase x).filter (fun z => dist z x = dist y x)).card ^ 2 ≤ Nat.log 2 n)).card ≤ n) →
    (∑ x ∈ B, ((B.erase x ×ˢ B.erase x).filter (fun p => dist p.1 x = dist p.2 x)).card) ^ 2 ≤
      K * n ^ 4 * (Nat.log 2 n + 1)

theorem main : H1 → H2 → OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1.H2 := by
  rintro hcs ⟨K, hK, h2⟩
  refine ⟨16 * K, by omega, ?_⟩
  filter_upwards [h2, eventually_ge_atTop (2 : ℕ)] with n hn hn2 B hcard hint hrich
  set S := ∑ x ∈ B, ((B.erase x).image (fun y => dist y x)).card
  set E := ∑ x ∈ B, ((B.erase x ×ˢ B.erase x).filter (fun p => dist p.1 x = dist p.2 x)).card
  have hE2 : E ^ 2 ≤ K * n ^ 4 * (Nat.log 2 n + 1) := hn B hcard hint hrich
  have hpin : n ^ 2 * (n - 1) ^ 2 ≤ S * E := by
    have := hcs B
    rwa [hcard] at this
  have hhalf : n ≤ 2 * (n - 1) := by omega
  have hsq : n ^ 4 ≤ 4 * (S * E) := by
    have h1 : n ^ 2 ≤ 4 * (n - 1) ^ 2 := by nlinarith
    have h2' : n ^ 4 ≤ 4 * (n ^ 2 * (n - 1) ^ 2) := by nlinarith
    exact h2'.trans (Nat.mul_le_mul_left 4 hpin)
  have h8 : n ^ 8 ≤ 16 * S ^ 2 * E ^ 2 := by
    have hsq2 : (n ^ 4) ^ 2 ≤ (4 * (S * E)) ^ 2 := Nat.pow_le_pow_left hsq 2
    calc n ^ 8 = (n ^ 4) ^ 2 := by ring
      _ ≤ (4 * (S * E)) ^ 2 := hsq2
      _ = 16 * S ^ 2 * E ^ 2 := by ring
  have hcomb : n ^ 8 ≤ (16 * K * (Nat.log 2 n + 1) * S ^ 2) * n ^ 4 := by
    calc n ^ 8 ≤ 16 * S ^ 2 * E ^ 2 := h8
      _ ≤ 16 * S ^ 2 * (K * n ^ 4 * (Nat.log 2 n + 1)) := Nat.mul_le_mul_left _ hE2
      _ = (16 * K * (Nat.log 2 n + 1) * S ^ 2) * n ^ 4 := by ring
  have hn4_pos : 0 < n ^ 4 := by positivity
  have hmul : n ^ 4 * n ^ 4 ≤ (16 * K * (Nat.log 2 n + 1) * S ^ 2) * n ^ 4 := by
    calc n ^ 4 * n ^ 4 = n ^ 8 := by ring
      _ ≤ (16 * K * (Nat.log 2 n + 1) * S ^ 2) * n ^ 4 := hcomb
  exact Nat.le_of_mul_le_mul_right hmul hn4_pos

end OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1_H2_R1

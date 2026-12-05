import OMAReductions.R_Erdos711_erdos_711_parts_i_R1_H1_R1

/-!
# Erdős Problem 711 (`R1.H1.R1.H1`): discharging `0 < y` and `0 < c` asymptotically

The parent subgoal asks that for every `η > 0`, eventually in `n` we have:
- `0 < y` where `y = ⌊n ^ (η / 4)⌋₊`,
- `0 < c` where `c = ⌊n ^ η / (1 + Real.log n) ^ 2⌋₊`,
- every prime `y < a ≤ X ≤ n` has at least `c` `y`-rough multiples in `(m, m + B * X]`.

Using `isLittleO_log_rpow_atTop`, `(1 + Real.log n) ^ 2 = o(n ^ η)` for every `η > 0`, so both
`0 < y` and `0 < c` hold unconditionally for all sufficiently large `n`. We prove both conjuncts
in `H1`, leaving only the `y`-rough prime-multiple counting inequality in `H2` (with `0 < y`,
`0 < c`, and `y < X` supplied).
-/

namespace OMA.R_Erdos711_erdos_711_parts_i_R1_H1_R1_H1_R1

open Filter

/-- Asymptotic positivity of the threshold parameters `y = ⌊n ^ (η / 4)⌋₊` and
`c = ⌊n ^ η / (1 + Real.log n) ^ 2⌋₊` for every `η > 0`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
    0 < ⌊(n : ℝ) ^ (η / 4)⌋₊ ∧ 0 < ⌊(n : ℝ) ^ η / (1 + Real.log (n : ℝ)) ^ 2⌋₊

/-- Pure `y`-rough prime-multiple supply core with `0 < y`, `0 < c`, and `y < X` certified. -/
def H2 : Prop := by
  classical
  exact ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
    let y := ⌊(n : ℝ) ^ (η / 4)⌋₊
    let B := ⌈(n : ℝ) ^ η⌉₊
    let c := ⌊(n : ℝ) ^ η / (1 + Real.log n) ^ 2⌋₊
    0 < y → 0 < c → ∀ X : ℕ, X ≤ n → y < X → ∀ m a : ℕ, a ≤ X → y < a → a.Prime →
      c ≤ ((Finset.Ioc m (m + B * X)).filter
        (fun v => a ∣ v ∧ ∀ p : ℕ, p.Prime → p ∣ v → y < p)).card

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R1_H1_R1.H1 := by
  classical
  intro hpos hcore η hη
  filter_upwards [hpos η hη, hcore η hη] with n ⟨hy, hc⟩ hmul
  refine ⟨hy, hc, fun X hXn m a haX hya hap => ?_⟩
  exact hmul hy hc X hXn (lt_of_lt_of_le hya haX) m a haX hya hap

end OMA.R_Erdos711_erdos_711_parts_i_R1_H1_R1_H1_R1

import OMAReductions.R_Erdos711_erdos_711_parts_i_R1_H1_R1

open Filter Finset
open scoped Classical

namespace OMA.R_Erdos711_erdos_711_parts_i_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (X y : ℕ) (T : Finset {a : ℕ // a ≤ X ∧ y < a ∧ a.Prime}),
    T.Nonempty → 1 ≤ X

def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
    let y := ⌊(n : ℝ) ^ (η / 4)⌋₊
    let B := ⌈(n : ℝ) ^ η⌉₊
    let c := ⌊(n : ℝ) ^ η / (1 + Real.log n) ^ 2⌋₊
    ∀ X : ℕ, 1 ≤ X → X ≤ n → ∀ m : ℕ,
      c < Nat.log (y + 1) (m + B * X) → ∀ T : Finset {a : ℕ // a ≤ X ∧ y < a ∧ a.Prime},
        T.Nonempty →
        c * (c - 1) < (Nat.log (y + 1) (B * X) + 1) * T.card →
        T.card ≤ (T.biUnion (fun a =>
          (Finset.Ioc m (m + B * X)).filter
            (fun v => a.val ∣ v ∧ ∀ p : ℕ, p.Prime → p ∣ v → y < p))).card

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R1_H1_R1.H2 := by
  intro h1 h2 η hη
  filter_upwards [h2 η hη] with n hn
  dsimp only at hn ⊢
  intro X hXn m hc T hcard
  by_cases hne : T.Nonempty
  · exact hn X (h1 X _ T hne) hXn m hc T hne hcard
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

end OMA.R_Erdos711_erdos_711_parts_i_R1_H1_R1_H2_R1

import OMAReductions.R_Erdos41_erdos_41_R2

/-!
# Erdős Problem 41 (`R2.H2`): Bolzano–Weierstrass two-cluster-point oscillation core

The parent subgoal asks to rule out a strictly increasing `B₃`-sequence `f : ℕ → ℕ` with cubic
growth `f n ≤ (d * (n + 1)) ^ 3`, quadratic short-interval difference multiplicity, and
non-convergent normalized ratio `a n = (f n : ℝ) / (n + 1) ^ 3`.

By Bolzano–Weierstrass on a compact interval `[0, B]` containing the eventually bounded
non-negative sequence `a n`, non-convergence unconditionally produces **two strictly separated
cluster points `0 ≤ L₁ < L₂`** attained along strictly increasing index subsequences
`φ, ψ : ℕ → ℕ`. We supply `(L₁, L₂, φ, ψ)` directly to the residual core `H2`.
-/

namespace OMA.R_Erdos41_erdos_41_R2_H2_R1

open Filter Topology

/-- Bolzano–Weierstrass extraction of two distinct cluster points for an eventually bounded
non-negative non-convergent sequence `a : ℕ → ℝ`. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℝ), (∀ n, 0 ≤ a n) → (∃ B : ℝ, ∀ᶠ n in atTop, a n ≤ B) →
    (¬ ∃ L : ℝ, Tendsto a atTop (𝓝 L)) →
    ∃ (L₁ L₂ : ℝ) (φ ψ : ℕ → ℕ),
      0 ≤ L₁ ∧ L₁ < L₂ ∧ StrictMono φ ∧ StrictMono ψ ∧
      Tendsto (a ∘ φ) atTop (𝓝 L₁) ∧ Tendsto (a ∘ ψ) atTop (𝓝 L₂)

/-- Oscillating `B₃`-sequence core equipped with two strictly separated cluster points
`0 ≤ L₁ < L₂` of `(f n : ℝ) / (n + 1) ^ 3` along strictly increasing subsequences `φ, ψ`. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ, StrictMono f → Erdos41.NtupleCondition (Set.range f) 3 →
    (∃ d : ℕ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, f n ≤ (d * (n + 1)) ^ 3) →
    (∃ C : ℕ, ∀ᶠ k : ℕ in atTop, ∀ D : Finset (ℕ × ℕ),
      (∀ p ∈ D, p.1 ∈ Set.range f ∧ p.2 ∈ Set.range f ∧ p.1 ≠ p.2 ∧
        p.1 ≤ p.2 + k ^ 3 ∧ p.2 ≤ p.1 + k ^ 3) → D.card ≤ C * k ^ 2) →
    (∃ (L₁ L₂ : ℝ) (φ ψ : ℕ → ℕ),
      0 ≤ L₁ ∧ L₁ < L₂ ∧ StrictMono φ ∧ StrictMono ψ ∧
      Tendsto (fun k => (f (φ k) : ℝ) / ((φ k : ℝ) + 1) ^ 3) atTop (𝓝 L₁) ∧
      Tendsto (fun k => (f (ψ k) : ℝ) / ((ψ k : ℝ) + 1) ^ 3) atTop (𝓝 L₂)) →
    False

theorem main : H1 → H2 → OMA.R_Erdos41_erdos_41_R2.H2 := by
  intro hbw hcore f hf hnt hgrowth hdiff hnotconv
  let a : ℕ → ℝ := fun n => (f n : ℝ) / ((n : ℝ) + 1) ^ 3
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n => by
    dsimp [a]; positivity
  have ha_bdd : ∃ B : ℝ, ∀ᶠ n in atTop, a n ≤ B := by
    rcases hgrowth with ⟨d, _, hd⟩
    refine ⟨(d : ℝ) ^ 3, hd.mono fun n hn => ?_⟩
    dsimp [a]
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 3 := by positivity
    rw [div_le_iff₀ hpos]
    have hreal : (f n : ℝ) ≤ ((d : ℝ) * ((n : ℝ) + 1)) ^ 3 := by exact_mod_cast hn
    linarith [show ((d : ℝ) * ((n : ℝ) + 1)) ^ 3 = (d : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 3 by ring]
  exact hcore f hf hnt hgrowth hdiff (hbw a ha_nonneg ha_bdd hnotconv)

end OMA.R_Erdos41_erdos_41_R2_H2_R1

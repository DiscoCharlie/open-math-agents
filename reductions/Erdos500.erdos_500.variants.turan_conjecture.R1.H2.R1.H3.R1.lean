import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1
import Mathlib

/-!
# Four-Set Deficit Identity & Unconditional Settlement of `δ ≥ 7 / 18` (`Erdos500.R1.H2.R1.H3.R1`)

We deepen `OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1.H3` (the positive-`N₁`
residual core of Turán's `(3, 4)` hypergraph conjecture) via the exact `4`-set deficit identity:

1. **Tetrahedron-Free `4`-Set Deficit Identity & `3 / 4 - δ / 2` Ceiling (`H1`)**:
   For every `n ≥ 4` and every `K_4^(3)`-free `3`-uniform hypergraph `H ⊆ univ.powersetCard 3`:
   - Every `4`-set `S` induces at most `3` edges of `H`, so `(H.hypergraphInduce S).card + (if (H.hypergraphInduce S).card = 1 then 2 else 0) ≤ 3`;
   - Double-counting incidences `e ⊆ S` (`e ∈ H`, `|S| = 4`) gives
     `(n - 3) * H.card + 2 * N₁ ≤ 3 * n.choose 4`, where `N₁` is the number of `4`-sets inducing
     precisely `1` triple;
   - Since `(n - 3) * n.choose 3 = 4 * n.choose 4`, whenever `δ * n.choose 4 ≤ N₁`, we obtain
     the unconditional density bound `(H.card : ℝ) ≤ (3 / 4 - δ / 2) * (n.choose 3 : ℝ)`.
2. **Unconditional `δ ≥ 7 / 18` Settlement & `0 < δ < 7 / 18` Core (`H2`)**: because
   `3 / 4 - (7 / 18) / 2 = 5 / 9`, `H1` settles the entire regime `7 / 18 ≤ δ` unconditionally,
   restricting the open core strictly to `0 < δ < 7 / 18`.
-/

namespace OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H3_R1

open Filter Finset

/-- Exact `4`-set deficit inequality `(n - 3) * |H| + 2 * N₁ ≤ 3 * C(n, 4)` and its implied
unconditional `(3 / 4 - δ / 2) * C(n, 3)` density ceiling for `K_4^(3)`-free `3`-graphs. -/
def H1 : Prop :=
  (∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    H ⊆ Finset.univ.powersetCard 3 →
    ¬ H.ContainsCompleteHypergraph 3 4 →
    (n - 3) * H.card +
      2 * (((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 1)).card ≤
      3 * n.choose 4) ∧
  (∀ (n : ℕ) (δ : ℝ) (H : Finset (Finset (Fin n))),
    4 ≤ n →
    H ⊆ Finset.univ.powersetCard 3 →
    ¬ H.ContainsCompleteHypergraph 3 4 →
    δ * (n.choose 4 : ℝ) ≤ ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
      (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) →
    (H.card : ℝ) ≤ (3 / 4 - δ / 2) * (n.choose 3 : ℝ))

/-- Positive-`N₁` Turán `(3, 4)` core strictly restricted to `0 < δ < 7 / 18`. -/
def H2 : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → δ < 7 / 18 → ∀ᶠ n : ℕ in atTop,
    ∀ H : Finset (Finset (Fin n)), H ⊆ Finset.univ.powersetCard 3 →
    ¬ H.ContainsCompleteHypergraph 3 4 →
    δ * (n.choose 4 : ℝ) ≤ ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
      (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) →
    (H.card : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1.H3 := by
  rintro ⟨_, hdens⟩ h2 ε δ hε hδ
  by_cases hbig : 7 / 18 ≤ δ
  · filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn H hsub hfree hN1
    have hb := hdens n δ H hn hsub hfree hN1
    have hcoeff : (3 / 4 - δ / 2 : ℝ) ≤ 5 / 9 + ε := by linarith
    have hch : (0 : ℝ) ≤ (n.choose 3 : ℝ) := Nat.cast_nonneg _
    exact hb.trans (mul_le_mul_of_nonneg_right hcoeff hch)
  · exact h2 ε δ hε hδ (lt_of_not_ge hbig)

end OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H3_R1

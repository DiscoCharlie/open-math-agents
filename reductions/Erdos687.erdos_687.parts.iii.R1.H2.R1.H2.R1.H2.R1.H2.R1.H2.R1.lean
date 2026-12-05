import OMAReductions.R_Erdos687_erdos_687_parts_iii_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Filter Finset Real

namespace OMA.R_Erdos687_erdos_687_parts_iii_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  (∀ η : ℝ, 0 < η → ∃ k : ℕ, (1 : ℝ) / (2 : ℝ) ^ k ≤ η) ∧
  (∀ x : ℕ, 2 ≤ x → 2 ≤ ∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, p) ∧
  (∀ ε : ℝ, 0 < ε → ∀ x : ℕ, 2 ≤ x → 1 ≤ ⌈(x : ℝ) ^ (1 + ε)⌉₊ / 2)

def H2 : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ k : ℕ,
    ∀ᶠ x : ℕ in Filter.atTop,
      let L := ⌈(x : ℝ) ^ (1 + ε)⌉₊ / 2
      let D := L / (Nat.log 2 L + 1)
      let Q := ∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, p
      let f : ℕ → ℝ := fun M =>
        ∑ d ∈ Q.divisors.filter (fun d => D < d),
          ((ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ)) *
            ∑ r ∈ (Finset.range d).filter (fun r => Nat.Coprime r d),
              Real.cos (2 * Real.pi * (r : ℝ) * ((M + L : ℕ) : ℝ) / (d : ℝ)) *
                (‖∑ u ∈ Finset.range L,
                  Complex.exp (((2 * Real.pi * (r : ℝ) * (u : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I)‖ ^ 2 /
                  (L : ℝ))
      2 ≤ Q → 1 ≤ L →
      (Q : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ k) ≤
        (((Finset.range Q).filter (fun M => f M < -((3 * θ / 4) * (L : ℝ)))).card : ℝ) →
      (Q : ℝ) / Real.sqrt (L : ℝ) ≤
        (((Finset.range Q).filter (fun M => f M < -((θ / 2) * (L : ℝ)))).card : ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos687_erdos_687_parts_iii_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  rcases h1 with ⟨hdyad, hQge, hLge⟩
  rcases h2 with ⟨θ, hθ0, hθ1, hbody⟩
  refine ⟨θ, hθ0, hθ1, ?_⟩
  intro ε hε0 hε1 η hη
  rcases hdyad η hη with ⟨k, hk⟩
  filter_upwards [hbody ε hε0 hε1 k, Filter.eventually_ge_atTop 2] with x hx hx2
  dsimp only at hx ⊢
  intro hcard
  have hQ2 : 2 ≤ ∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, p := hQge x hx2
  have hL1 : 1 ≤ ⌈(x : ℝ) ^ (1 + ε)⌉₊ / 2 := hLge ε hε0 x hx2
  have hQ1 : (1 : ℝ) ≤ (∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, p : ℕ) := by
    exact_mod_cast (by omega : 1 ≤ ∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, p)
  have hrpow : ((∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, p : ℕ) : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ k) ≤
      ((∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, p : ℕ) : ℝ) ^ η :=
    Real.rpow_le_rpow_of_exponent_le hQ1 hk
  exact hx hQ2 hL1 (le_trans hrpow hcard)

end OMA.R_Erdos687_erdos_687_parts_iii_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

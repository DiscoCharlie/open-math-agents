import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

open Filter Finset Real
open scoped Classical

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ x : ℝ, 0 < x → ∃ k : ℕ, (1 : ℝ) / (2 : ℝ) ^ k ≤ x ∧
    ∀ z : ℝ, 1 ≤ z → z ^ ((1 : ℝ) / (2 : ℝ) ^ k) ≤ z ^ x

def H2 : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∀ᶠ z : ℝ in atTop,
    let L := log z; let w := L / (log L) ^ 2; let Z := exp (L / log L)
    ∀ (R θ : ℝ) (H : ℕ) (C0 : ℤ), z ^ ((1 : ℝ) / (2 : ℝ) ^ k) ≤ R → ξ / 4 ≤ θ → θ ≤ ξ → 0 < H →
      Int.gcd C0 (H : ℤ) = 1 → (H : ℝ) ≤ R ^ ((4 : ℝ) / 5) →
      max (H : ℝ) (|(C0 : ℝ)| / R) / (H : ℝ) ≤ Z ^ 12 →
      let P := (Nat.primesLE ⌊(1 + θ) * R⌋₊) \ (Nat.primesLE ⌊R⌋₊)
      let d0 := ∏ t ∈ (Nat.primesLE ⌊w⌋₊).filter (· ∣ H), t
      let d1 := ∏ t ∈ (Nat.primesLE ⌊w⌋₊).filter (fun t => ¬t ∣ H), t
      let ml := min ((C0 : ℝ) / R) ((C0 : ℝ) / ((1 + ξ) * R))
      let mlen := (H : ℝ) + ξ * (|(C0 : ℝ)| / R)
      let U := ((Ico ⌈ml⌉ ⌈ml + mlen⌉).filter (fun m => m.natAbs.Coprime H)) ×ˢ
        (((range d1).filter (fun u => u.Coprime d1)) ×ˢ range d0)
      let aw := (H : ℝ) / ((H.totient : ℝ) * mlen * (d0 : ℝ) * (d1.totient : ℝ))
      0 ≤ w ∧ (∀ p ∈ P, p.Prime ∧ w < (p : ℝ)) ∧
      ∀ E : ℤ × ℕ × ℕ → Prop,
        ((P.filter fun p => H.Coprime p ∧
          let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
          E ((C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ), p % d1, k % d0)).card : ℝ) / (P.card : ℝ) ≤
        C * ((U.filter E).card : ℝ) * aw

def H3 : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ w0 : ℝ, 2 ≤ w0 ∧
    ∀ (J N : ℕ) (w M : ℝ) (b : ℤ) (step : ℕ) (a : ℕ → ℕ),
      w0 ≤ w → w ^ ((1 : ℝ) / (2 : ℝ) ^ k) ≤ M → ((N - J : ℕ) : ℝ) ≤ M →
      (∀ t : ℕ, t.Prime → (t : ℝ) ≤ w → step.Coprime t) →
      (((Ico J N).filter fun j : ℕ => ∀ t ∈ Nat.primesLE ⌊w⌋₊,
        ¬Int.ModEq (t : ℤ) (b + (step : ℤ) * (j : ℤ)) (a t : ℤ)).card : ℝ) ≤
      C * M * ∏ t ∈ Nat.primesLE ⌊w⌋₊, (1 - (t : ℝ)⁻¹)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3
  refine ⟨?_, ?_⟩
  · intro α hα
    rcases h1 α hα with ⟨k, _, hpow⟩
    rcases h2 k with ⟨C, hC, hξ⟩
    refine ⟨C, hC, fun ξ hξ0 hξ1 => ?_⟩
    filter_upwards [hξ ξ hξ0 hξ1, Filter.eventually_ge_atTop (1 : ℝ)] with z hz hz1
    dsimp only at hz ⊢
    intro R θ H C0 hR hθ1 hθ2 hH hgcd hHR hmax
    exact hz R θ H C0 (le_trans (hpow z hz1) hR) hθ1 hθ2 hH hgcd hHR hmax
  · intro η hη
    rcases h1 η hη with ⟨k, _, hpow⟩
    rcases h3 k with ⟨C, hC, w0, hw0, hbound⟩
    refine ⟨C, hC, w0, hw0, fun J N w M b step a hw hM hNJ hcop => ?_⟩
    exact hbound J N w M b step a hw (le_trans (hpow w (by linarith)) hM) hNJ hcop

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

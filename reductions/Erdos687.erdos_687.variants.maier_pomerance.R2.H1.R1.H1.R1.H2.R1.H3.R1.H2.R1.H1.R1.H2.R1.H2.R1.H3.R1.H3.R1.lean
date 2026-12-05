import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

open Filter Finset Real
open scoped Classical

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ x : ℝ, 0 < x → ∃ k : ℕ, (1 : ℝ) / (2 : ℝ) ^ k ≤ x ∧
    ∀ z : ℝ, 1 ≤ z → z ^ ((1 : ℝ) / (2 : ℝ) ^ k) ≤ z ^ x

def H2 : Prop := ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
 ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∀ m : ℕ, ∀ᶠ z : ℝ in atTop,
  1 < z ∧
  let L := log z; let w := L / (log L) ^ 2; let Z := exp (L / log L)
  ∀ (R θ : ℝ), z ^ ((1 : ℝ) / (2 : ℝ) ^ k) ≤ R → ξ / 4 ≤ θ → θ ≤ ξ →
   ∀ (H : ℕ) (C0 : ℤ), 2 ≤ H → Int.gcd C0 (H : ℤ) = 1 →
    R ^ ((4 : ℝ) / 5) ≤ (H : ℝ) → (H : ℝ) ≤ R * Z ^ 11 →
    max (H : ℝ) (|(C0 : ℝ)| / R) / (H : ℝ) ≤ Z ^ 12 →
    let P := (Nat.primesLE ⌊(1 + θ) * R⌋₊) \ (Nat.primesLE ⌊R⌋₊)
    let d0 := ∏ t ∈ (Nat.primesLE ⌊w⌋₊).filter (· ∣ H), t
    let d1 := ∏ t ∈ (Nat.primesLE ⌊w⌋₊).filter (fun t => ¬t ∣ H), t
    let Fset := ((range d0).filter (fun u => u.Coprime d0)) ×ˢ range d0 ×ˢ
      ((range d1).filter (fun u => u.Coprime d1)) ×ˢ range d1
    0 ≤ w ∧ (∀ p ∈ P, p.Prime ∧ w < (p : ℝ)) ∧
    ∀ E : ℕ × ℕ × ℕ × ℕ → Prop,
     ((P.filter fun p => H.Coprime p ∧
       let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
       E (p % d0, k % d0, p % d1, (((C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ)) % (d1 : ℤ)).toNat)).card : ℝ) / (P.card : ℝ) ≤
     C * ((Fset.filter E).card : ℝ) / ((d0.totient : ℝ) * (d0 : ℝ) * (d1.totient : ℝ) * (d1 : ℝ)) + (1 : ℝ) / (2 : ℝ) ^ m

theorem main : H1 → H2 →
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2
  intro α hα
  rcases h1 α hα with ⟨k, _, hpow⟩
  rcases h2 k with ⟨C, hC, hξ⟩
  refine ⟨C, hC, fun ξ hξ0 hξ1 ε hε => ?_⟩
  rcases h1 ε hε with ⟨m, hm, _⟩
  filter_upwards [hξ ξ hξ0 hξ1 m] with z hz
  refine ⟨hz.1, ?_⟩
  dsimp only at hz ⊢
  intro R θ hR hθ1 hθ2 H C0 hH hgcd hHR1 hHR2 hmax
  rcases hz.2 R θ (le_trans (hpow z hz.1.le) hR) hθ1 hθ2 H C0 hH hgcd hHR1 hHR2 hmax with
    ⟨hw0, hP, hE⟩
  refine ⟨hw0, hP, fun E => le_trans (hE E) (by linarith)⟩

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

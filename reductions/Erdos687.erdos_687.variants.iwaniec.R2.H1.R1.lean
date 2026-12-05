import OMAReductions.R_Erdos687_erdos_687_variants_iwaniec_R2

namespace OMA.R_Erdos687_erdos_687_variants_iwaniec_R2_H1_R1

open Filter

def H1 : Prop :=
  (∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ x : ℕ, X₀ ≤ x → ∀ a : ℕ → ℕ,
    (∀ p ∈ (x / 2).primesLE, a p < p) →
    let small := (x / 2).primesLE
    let S := (Finset.Icc 1 (x ^ 2)).filter fun n => ∀ p ∈ small, n % p ≠ a p
    1000 * (x / (x.log2 + 1)) ^ 2 < S.card) →
  ∀ᶠ x : ℕ in atTop, ∀ a : ℕ → ℕ,
    let small := (x / 2).primesLE
    let S := (Finset.Icc 1 (x ^ 2)).filter fun n => ∀ p ∈ small, n % p ≠ a p % p
    1000 * (x / (x.log2 + 1)) ^ 2 < S.card

def H2 : Prop :=
  ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ x : ℕ, X₀ ≤ x → ∀ a : ℕ → ℕ,
    (∀ p ∈ (x / 2).primesLE, a p < p) →
    let small := (x / 2).primesLE
    let S := (Finset.Icc 1 (x ^ 2)).filter fun n => ∀ p ∈ small, n % p ≠ a p
    1000 * (x / (x.log2 + 1)) ^ 2 < S.card

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_iwaniec_R2.H1 := fun h1 h2 => h1 h2

end OMA.R_Erdos687_erdos_687_variants_iwaniec_R2_H1_R1

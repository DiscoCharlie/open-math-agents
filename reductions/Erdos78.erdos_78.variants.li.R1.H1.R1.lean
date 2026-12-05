import OMAReductions.R_Erdos78_erdos_78_variants_li_R1

namespace OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1

open Filter ComplexityTheory Erdos78

def H1 : Prop :=
  (∃ D W₀ : ℕ, 1 ≤ W₀ ∧ ∃ f : List Bool × ℕ × ℕ → Bool, IsPolyTime f ∧
    ∀ w : ℕ, W₀ ≤ w → ∀ A B : Finset ℕ,
      (∀ a ∈ A, a < 2 ^ w) → (∀ b ∈ B, b < 2 ^ w) →
      A.card = w ^ D → B.card = w ^ D →
      ∀ c : Bool, ∃ u ∈ A, ∃ v ∈ B, f (List.replicate w true, u, v) = c) →
  ∃ D : ℕ, ∃ f : List Bool × ℕ × ℕ → Bool, IsPolyTime f ∧
    ∀ᶠ w : ℕ in atTop, ∀ A B : Finset ℕ,
      (∀ a ∈ A, a < 2 ^ w) → (∀ b ∈ B, b < 2 ^ w) →
      w ^ D ≤ A.card → w ^ D ≤ B.card →
      ∀ c : Bool, ∃ u ∈ A, ∃ v ∈ B, f (List.replicate w true, u, v) = c

def H2 : Prop :=
  ∃ D W₀ : ℕ, 1 ≤ W₀ ∧ ∃ f : List Bool × ℕ × ℕ → Bool, IsPolyTime f ∧
    ∀ w : ℕ, W₀ ≤ w → ∀ A B : Finset ℕ,
      (∀ a ∈ A, a < 2 ^ w) → (∀ b ∈ B, b < 2 ^ w) →
      A.card = w ^ D → B.card = w ^ D →
      ∀ c : Bool, ∃ u ∈ A, ∃ v ∈ B, f (List.replicate w true, u, v) = c

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_li_R1.H1 := fun h1 h2 => h1 h2

end OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1

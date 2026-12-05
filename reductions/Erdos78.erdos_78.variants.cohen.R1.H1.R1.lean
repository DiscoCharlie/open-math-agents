import OMAReductions.R_Erdos78_erdos_78_variants_cohen_R1

namespace OMA.R_Erdos78_erdos_78_variants_cohen_R1_H1_R1

open Filter Real ComplexityTheory Erdos78

def H1 : Prop :=
  (∃ D N : ℕ, 1 ≤ D ∧ 16 ≤ N ∧ ∃ f : ℕ × ℕ × ℕ → Bool, IsPolyTime f ∧
    ∀ n : ℕ, N ≤ n → ∀ A B : Finset (Fin n),
      (2 : ℝ) ^ (log (log n)) ^ D ≤ (A.card : ℝ) →
      (2 : ℝ) ^ (log (log n)) ^ D ≤ (B.card : ℝ) →
      ∀ b : Bool, ∃ u ∈ A, ∃ v ∈ B, f (n, u.val, v.val) = b) →
  ∃ D > (0 : ℝ), ∃ f : ℕ × ℕ × ℕ → Bool, IsPolyTime f ∧
    ∀ᶠ n : ℕ in atTop, ∀ A B : Finset (Fin n),
      ⌈(2 : ℝ) ^ (log (log n)) ^ D⌉₊ ≤ A.card →
      ⌈(2 : ℝ) ^ (log (log n)) ^ D⌉₊ ≤ B.card →
      ∀ b : Bool, ∃ u ∈ A, ∃ v ∈ B, f (n, u.val, v.val) = b

def H2 : Prop :=
  ∃ D N : ℕ, 1 ≤ D ∧ 16 ≤ N ∧ ∃ f : ℕ × ℕ × ℕ → Bool, IsPolyTime f ∧
    ∀ n : ℕ, N ≤ n → ∀ A B : Finset (Fin n),
      (2 : ℝ) ^ (log (log n)) ^ D ≤ (A.card : ℝ) →
      (2 : ℝ) ^ (log (log n)) ^ D ≤ (B.card : ℝ) →
      ∀ b : Bool, ∃ u ∈ A, ∃ v ∈ B, f (n, u.val, v.val) = b

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_cohen_R1.H1 := fun h1 h2 => h1 h2

end OMA.R_Erdos78_erdos_78_variants_cohen_R1_H1_R1

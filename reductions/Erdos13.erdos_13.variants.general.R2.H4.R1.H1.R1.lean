import OMAReductions.R_Erdos13_erdos_13_variants_general_R2_H4_R1

open Finset
open scoped Classical

namespace OMA.R_Erdos13_erdos_13_variants_general_R2_H4_R1_H1_R1

def H1 : Prop :=
  (∀ (r : ℕ) (A : Finset ℕ), A ⊆ Icc 1 ((r + 1) * 0) →
    (r + 1) * (A.filter (fun x => (r + 1) * 0 < 2 * x)).card ≤
      r * 0 + (Ioc (r * 0) ((r + 1) * 0) ∩ A).card) ∧
  (∀ (r m : ℕ) (A : Finset ℕ), 3 ≤ r →
    Ioc (r * m) ((r + 1) * m) ∩ A ⊆ A.filter (fun x => (r + 1) * m < 2 * x))

def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → r < 2 ^ (2 ^ 102 : ℕ) → ∃ C : ℕ,
    ∀ (m : ℕ) (A : Finset ℕ), 1 ≤ m → A ⊆ Icc 1 ((r + 1) * m) →
      Ioc (r * m) ((r + 1) * m) ∩ A ⊆ A.filter (fun x => (r + 1) * m < 2 * x) →
      (∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬ a ∣ ∑ i, b i) →
      (r + 1) * (A.filter (fun x => (r + 1) * m < 2 * x)).card ≤
        r * m + (Ioc (r * m) ((r + 1) * m) ∩ A).card + C

theorem main : H1 → H2 → OMA.R_Erdos13_erdos_13_variants_general_R2_H4_R1.H1 := by
  intro h1 h2 r hr3 hrhi
  rcases h1 with ⟨hm0, hsub⟩
  rcases h2 r hr3 hrhi with ⟨C, hC⟩
  refine ⟨C, fun m A hA hfree => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact le_trans (hm0 r A hA) (Nat.le_add_right _ C)
  · exact hC m A hm hA (hsub r m A hr3) hfree

end OMA.R_Erdos13_erdos_13_variants_general_R2_H4_R1_H1_R1

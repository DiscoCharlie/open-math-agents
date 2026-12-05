import OMAReductions.R_Erdos120_erdos_120_R3

namespace OMA.R_Erdos120_erdos_120_R3_H2_R1

open MeasureTheory Set Erdos120

def H1 : Prop :=
  ∀ (A : Set ℝ) (U : ℕ → Set ℝ),
    (∀ m : ℕ, 1 ≤ m → ∃ F : Finset ℝ, (F : Set ℝ) ⊆ A ∧
      ∀ a b : ℝ, 1 ≤ m * |a| → |a| ≤ m → |b| ≤ m → ∃ x ∈ F, a * x + b ∈ U m) →
    ∀ m : ℕ, ∃ F : Finset ℝ, (F : Set ℝ) ⊆ A ∧
      ∀ a b : ℝ, 1 ≤ m * |a| → |a| ≤ m → |b| ≤ m → ∃ x ∈ F, a * x + b ∈ U m

def H2 : Prop :=
  ∀ A : Set ℝ, A.Infinite → ∃ U : ℕ → Set ℝ, (∀ m, IsOpen (U m)) ∧
    (∑' m, volume (U m)) < 1 ∧ ∀ m : ℕ, 1 ≤ m → ∃ F : Finset ℝ, (F : Set ℝ) ⊆ A ∧
      ∀ a b : ℝ, 1 ≤ m * |a| → |a| ≤ m → |b| ≤ m →
        ∃ x ∈ F, a * x + b ∈ U m

theorem main : H1 → H2 → OMA.R_Erdos120_erdos_120_R3.H2 := by
  intro h1 h2 A hA
  obtain ⟨U, hopen, hvol, hhit⟩ := h2 A hA
  exact ⟨U, hopen, hvol, h1 A U hhit⟩

end OMA.R_Erdos120_erdos_120_R3_H2_R1

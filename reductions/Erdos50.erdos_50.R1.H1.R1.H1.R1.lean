import OMAReductions.R_Erdos50_erdos_50_R1_H1_R1

open Filter Set Topology

namespace OMA.R_Erdos50_erdos_50_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (f : ℝ → ℝ) (x y : ℝ), x ∈ Ioo (0 : ℝ) 1 →
    (HasDerivWithinAt f y (Icc (0 : ℝ) 1) x ↔ HasDerivAt f y x)

def H2 : Prop :=
  ∀ f : ℝ → ℝ,
    (∀ c ∈ Icc (0 : ℝ) 1, {n : ℕ | (Nat.totient n : ℝ) < c * n}.HasDensity (f c)) →
    ∀ x ∈ Ioo (0 : ℝ) 1, Irrational x →
      x ∈ closure {r : ℝ | ∃ n : ℕ, r = (Nat.totient n : ℝ) / n} →
        ¬ ∃ y > (0 : ℝ), HasDerivAt f y x

theorem main : H1 → H2 → OMA.R_Erdos50_erdos_50_R1_H1_R1.H1 := by
  intro h1 h2 f hf x hx hirr hcl ⟨y, hy, hdw⟩
  exact h2 f hf x hx hirr hcl ⟨y, hy, (h1 f x y hx).mp hdw⟩

end OMA.R_Erdos50_erdos_50_R1_H1_R1_H1_R1

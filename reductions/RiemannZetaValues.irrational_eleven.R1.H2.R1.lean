import OMAReductions.R_RiemannZetaValues_irrational_eleven_R1

open Filter Topology

namespace OMA.R_RiemannZetaValues_irrational_eleven_R1_H2_R1

def H1 : Prop :=
  ∀ P : ℕ → Prop, (∀ N : ℕ, ∃ n : ℕ, max N 1 ≤ n ∧ P n) → ∃ᶠ n : ℕ in atTop, P n

def H2 : Prop :=
  let S (n : ℕ) : ℚ := ∑ k ∈ Finset.Icc 1 (2*n),
      let v : ℚ := 1 / (k : ℚ)^4
      let A := ∑ j ∈ Finset.Icc 1 (k-1), 1 / (j : ℚ)^4
      let B := ∑ j ∈ Finset.Icc 1 (k-1), 1 / (j : ℚ)^8
      5 * (-1 : ℚ)^(k+1) / (2 * (k : ℚ)^3 * ((2*k).choose k : ℚ)) *
        (v^2 + 5*v*A + (25*A^2 - 15*B)/2)
  ∀ N : ℕ, ∃ n : ℕ, max N 1 ≤ n ∧ ∃ q : ℕ, 2 ^ n ≤ q ∧ q ≤ 4 ^ n ∧
    (2 : ℤ) ^ n * (((q : ℤ) * (S n).num) % ((S n).den : ℤ)) < ((S n).den : ℤ)

theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_eleven_R1.H2 := by
  intro h1 h2
  dsimp only [OMA.R_RiemannZetaValues_irrational_eleven_R1.H2, H2] at h2 ⊢
  exact h1 _ h2

end OMA.R_RiemannZetaValues_irrational_eleven_R1_H2_R1

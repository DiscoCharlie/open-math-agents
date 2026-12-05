import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1_H1_R1_H4_R1

open Finset Function

def H1 : Prop :=
  ∀ n : ℕ, 2048 < n → n % 4 = 3 → n % 16 ∉ ([3] : List ℕ) → n % 32 ∉ ([11, 23] : List ℕ) →
    n % 256 ∉ ([7, 15, 39, 59, 79, 95, 123, 135, 143, 175, 187, 199, 219] : List ℕ) →
    2075 ≤ n ∧ n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167,
      191, 207, 223, 231, 239, 251, 255] : List ℕ)

def H2 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2075 ≤ n →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167,
      191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    ∃ k : ℕ,
      let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
      T^[k] n < n ∧ s ≤ n - T^[k] n

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 n hn h4 h16 h32 h256
  rcases h1 n hn h4 h16 h32 h256 with ⟨hn', hmem⟩
  exact h2 n hn' hmem

end OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1_H1_R1_H4_R1

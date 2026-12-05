import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R1

namespace OMA.R_Erdos1135_erdos_1135_R1_H2_R1_H1_R1

open CollatzConjecture Function Finset

def H1 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ (n k : ℕ), k ≤ 20 →
    3 ^ ((range k).filter fun i => T^[i] (n % 2 ^ 20) % 2 = 1).card < 2 ^ k →
    3 ^ ((range k).filter fun i => T^[i] n % 2 = 1).card < 2 ^ k

def H2 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ n : ℕ, 860179 < n → n % 9 = 5 →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167,
      191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    (∀ k ≤ 20, 2 ^ k ≤ 3 ^ ((range k).filter fun i => T^[i] (n % 2 ^ 20) % 2 = 1).card) →
    (∀ B : ℕ, ∃ i : ℕ, B < T^[i] n) →
    ∃ k : ℕ, 3 ^ ((range k).filter fun i => T^[i] n % 2 = 1).card < 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R1_H2_R1.H1 := by
  intro h1 h2 n hn h9 h256 hunb
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  by_cases hcross : ∃ k ≤ 20,
      3 ^ ((range k).filter fun i => T^[i] (n % 2 ^ 20) % 2 = 1).card < 2 ^ k
  · rcases hcross with ⟨k, hk, hlt⟩
    exact ⟨k, h1 n k hk hlt⟩
  · push_neg at hcross
    exact h2 n hn h9 h256 hcross hunb

end OMA.R_Erdos1135_erdos_1135_R1_H2_R1_H1_R1

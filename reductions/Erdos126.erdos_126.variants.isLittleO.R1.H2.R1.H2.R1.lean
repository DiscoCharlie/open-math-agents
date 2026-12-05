import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1

open Filter Asymptotics
open scoped Classical

namespace OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ j : ℕ, m ≤ 2 ^ j

def H2 : Prop :=
  ∀ j : ℕ, ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k →
    ∃ A : Finset ℕ, A.card = 2 ^ k ∧
      2 ^ j * k * (∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card ≤ 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  rcases h1 m hm with ⟨j, hj⟩
  rcases h2 j with ⟨K, hK, hbody⟩
  refine ⟨K, hK, fun k hk => ?_⟩
  rcases hbody k hk with ⟨A, hcard, hpf⟩
  refine ⟨A, hcard, ?_⟩
  have hle : m * k ≤ 2 ^ j * k := Nat.mul_le_mul_right k hj
  exact le_trans (Nat.mul_le_mul_right _ hle) hpf

end OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1_H2_R1

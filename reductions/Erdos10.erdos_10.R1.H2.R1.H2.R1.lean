import OMAReductions.R_Erdos10_erdos_10_R1_H2_R1

namespace OMA.R_Erdos10_erdos_10_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (m p : ℕ) (S : Finset ℕ), p.Prime → 3 ≤ p →
    m = (p - 1) / 2 + ∑ e ∈ S, 2 ^ e →
    2 * m + 1 = p + 2 * ∑ e ∈ S, 2 ^ e

def H2 : Prop :=
  ∃ k M : ℕ, ∀ m : ℕ, M ≤ m →
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧
      ∃ S : Finset ℕ, S ⊆ Finset.range (Nat.log 2 m + 1) ∧ S.card ≤ k ∧
        m = (p - 1) / 2 + ∑ e ∈ S, 2 ^ e

theorem main : H1 → H2 → OMA.R_Erdos10_erdos_10_R1_H2_R1.H2 := by
  intro h1 h2
  rcases h2 with ⟨k, M, hM⟩
  refine ⟨k, M, fun m hm => ?_⟩
  rcases hM m hm with ⟨p, hp, hp3, S, hsub, hcard, heq⟩
  exact ⟨p, hp, hp3, S, hsub, hcard, h1 m p S hp hp3 heq⟩

end OMA.R_Erdos10_erdos_10_R1_H2_R1_H2_R1

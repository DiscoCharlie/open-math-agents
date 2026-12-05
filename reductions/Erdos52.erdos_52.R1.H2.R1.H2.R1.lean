import OMAReductions.R_Erdos52_erdos_52_R1_H2_R1

open Finset
open scoped Pointwise

namespace OMA.R_Erdos52_erdos_52_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (m : ℕ) (S : Finset ℤ) (M : ℕ), 1 ≤ m →
    (S + S).card ≤ M →
    S.card ^ (2 * m + 1) < (min (addEnergy S S) (mulEnergy S S)) ^ m →
    2 ≤ S.card ∧ 3 ≤ M

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ A : ℕ, 0 < A ∧ ∀ (S : Finset ℤ) (M : ℕ),
    2 ≤ S.card → 3 ≤ M →
    (S + S).card ≤ M → (S * S).card ≤ M →
    S.card ^ (2 * m + 1) < (min (addEnergy S S) (mulEnergy S S)) ^ m →
    (∀ x ∈ S, S.card ≤ 8 * (S.filter (fun y =>
      S.card ^ 2 ≤ 8 * M * ((S ×ˢ S).filter (fun p => p.1 + p.2 = x + y)).card ∧
      S.card ^ 2 ≤ 8 * M * ((S ×ˢ S).filter (fun p => p.1 * p.2 = x * y)).card)).card) →
    S.card ^ (2 * m - 1) ≤ (A * M) ^ m

theorem main : H1 → H2 → OMA.R_Erdos52_erdos_52_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  rcases h2 m hm with ⟨A, hA, hbody⟩
  refine ⟨A, hA, fun S M hadd hmul hen hpop => ?_⟩
  rcases h1 m S M hm hadd hen with ⟨hS2, hM3⟩
  exact hbody S M hS2 hM3 hadd hmul hen hpop

end OMA.R_Erdos52_erdos_52_R1_H2_R1_H2_R1

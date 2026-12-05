import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1

open Nat Finset

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ a p e : ℕ, 262 ≤ a → Odd a →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → a % (2 * d) ≠ d) →
    (∀ r ∈ a.primeFactors, r ∈ ({3, 5, 7, 11, 13} : Finset ℕ) ∨ 258 ≤ r) →
    (∀ d ∈ ({263, 283, 293, 337, 367, 397, 443, 449} : Finset ℕ), ¬ d ∣ a) →
    p.Prime → 5 ≤ p → 0 < e → a = p ^ e → 269 ≤ p

def H2 : Prop :=
  ∃ A : ℕ, ∀ n p e : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 3) → n.factorization 3 = 5 →
    let a := padicValNat 2 n
    262 ≤ a → 61 ∣ n → 31 ∣ n → Odd a →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → a % (2 * d) ≠ d) →
    (∀ r ∈ a.primeFactors, r ∈ ({3, 5, 7, 11, 13} : Finset ℕ) ∨ 258 ≤ r) →
    (∀ d ∈ ({263, 283, 293, 337, 367, 397, 443, 449} : Finset ℕ), ¬ d ∣ a) →
    p.Prime → 269 ≤ p → 0 < e → a = p ^ e → (p % 3 = 2 → e ≤ 4) →
    (n.primeFactors.filter (fun r => r % 12 = 1)).card ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2
  rcases h2 with ⟨A, hA⟩
  refine ⟨A, fun n p e hup hsq h3 h262 h61 h31 hodd hd hpf hbad hp hp5 he ha hmod3 => ?_⟩
  have hp269 := h1 (padicValNat 2 n) p e h262 hodd hd hpf hbad hp hp5 he ha
  exact hA n p e hup hsq h3 h262 h61 h31 hodd hd hpf hbad hp hp269 he ha hmod3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1

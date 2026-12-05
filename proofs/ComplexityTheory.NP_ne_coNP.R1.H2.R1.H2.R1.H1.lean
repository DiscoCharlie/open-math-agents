import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1_H2_R1

/-!
Proof of `ComplexityTheory.NP_ne_coNP.R1.H2.R1.H2.R1.H1`.

For any `q : Polynomial ℕ`, let `M = ∑ i ∈ q.support, q.coeff i` and `deg = q.natDegree`.
For every `n : ℕ`:
1. Every term `q.coeff i * n ^ i` (`i ∈ q.support`) satisfies `n ^ i ≤ (n + 2) ^ deg` since
   `i ≤ deg` and `1 ≤ n + 2`, so `q.eval n ≤ M * (n + 2) ^ deg`.
2. Since `M ≤ 2 ^ M ≤ (n + 2) ^ M`, multiplying gives
   `q.eval n ≤ (n + 2) ^ M * (n + 2) ^ deg = (n + 2) ^ (M + deg)`.
-/

namespace OMA.P_ComplexityTheory_NP_ne_coNP_R1_H2_R1_H2_R1_H1

open Finset

end OMA.P_ComplexityTheory_NP_ne_coNP_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1_H2_R1.H1 := by
  intro q
  let M : ℕ := ∑ i ∈ q.support, q.coeff i
  refine ⟨M + q.natDegree, fun n => ?_⟩
  have hterm : ∀ i ∈ q.support, q.coeff i * n ^ i ≤ q.coeff i * (n + 2) ^ q.natDegree := by
    intro i hi
    have hdeg : i ≤ q.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
    refine Nat.mul_le_mul_left _ ?_
    calc n ^ i ≤ (n + 2) ^ i := Nat.pow_le_pow_left (by omega) i
      _ ≤ (n + 2) ^ q.natDegree := Nat.pow_le_pow_right (by omega) hdeg
  have heval : q.eval n ≤ M * (n + 2) ^ q.natDegree := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    calc ∑ i ∈ q.support, q.coeff i * n ^ i
        ≤ ∑ i ∈ q.support, q.coeff i * (n + 2) ^ q.natDegree := Finset.sum_le_sum hterm
      _ = M * (n + 2) ^ q.natDegree := (Finset.sum_mul q.support (fun i => q.coeff i) _).symm
  have hM : M ≤ (n + 2) ^ M :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) M)
  calc q.eval n
      ≤ M * (n + 2) ^ q.natDegree := heval
    _ ≤ (n + 2) ^ M * (n + 2) ^ q.natDegree := Nat.mul_le_mul_right _ hM
    _ = (n + 2) ^ (M + q.natDegree) := (pow_add (n + 2) M q.natDegree).symm

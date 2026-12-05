import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1

open Nat Finset

private lemma odd_mul_mod_two_mul {d q : ℕ} (hq : Odd q) : (d * q) % (2 * d) = d := by
  rcases hq with ⟨k, rfl⟩
  have heq : d * (2 * k + 1) = (2 * d) * k + d := by ring
  rw [heq, Nat.mul_add_mod]
  by_cases hd : d = 0
  · subst hd; simp
  · exact Nat.mod_eq_of_lt (by omega)

private lemma prime_ge_269 (p : ℕ) (hp : p.Prime) (h258 : 258 ≤ p) (hne : p ≠ 263) : 269 ≤ p := by
  by_contra hlt
  have hcases : p = 258 ∨ p = 259 ∨ p = 260 ∨ p = 261 ∨ p = 262 ∨
      p = 264 ∨ p = 265 ∨ p = 266 ∨ p = 267 ∨ p = 268 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact absurd hp (by norm_num)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro a p e h262 hodd hd hpf hbad hp hp5 he ha
  have hp_mem : p ∈ a.primeFactors := by
    rw [ha, Nat.primeFactors_pow p (by omega : e ≠ 0), hp.primeFactors]
    simp
  have hp_range := hpf p hp_mem
  rcases hp_range with hsmall | h258
  · simp only [mem_insert, mem_singleton] at hsmall
    have hp_val : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by omega
    have he2 : 2 ≤ e := by
      by_contra hlt
      have he1 : e = 1 := by omega
      rw [he1, pow_one] at ha
      omega
    have hd_bounds : 10 ≤ p ^ 2 ∧ p ^ 2 ≤ 257 ∧ p ^ 2 ∉ ({11, 13} : Finset ℕ) := by
      rcases hp_val with rfl | rfl | rfl | rfl <;> decide
    have hdecomp : a = p ^ 2 * p ^ (e - 2) := by
      rw [ha, ← pow_add, show 2 + (e - 2) = e by omega]
    have hq_odd : Odd (p ^ (e - 2)) := by
      have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
      exact hp_odd.pow
    have hmod : a % (2 * p ^ 2) = p ^ 2 := by
      rw [hdecomp]
      exact odd_mul_mod_two_mul hq_odd
    exact (hd (p ^ 2) hd_bounds.1 hd_bounds.2.1 hd_bounds.2.2 hmod).elim
  · have hne263 : p ≠ 263 := by
      intro h263
      subst h263
      apply hbad 263 (by decide)
      rw [ha]
      exact dvd_pow_self 263 (by omega)
    exact prime_ge_269 p hp h258 hne263

import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R1_H1_R1

private lemma two_mem_digits_of_div_mod : ∀ (k m : ℕ), (m / 3 ^ k) % 3 = 2 → 2 ∈ Nat.digits 3 m
  | 0, m, hm => by
    have hm0 : m ≠ 0 := by omega
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hm0)]
    simp only [pow_zero, Nat.div_one] at hm
    rw [hm]
    exact List.mem_cons_self ..
  | k + 1, m, hm => by
    have hm_div : ((m / 3) / 3 ^ k) % 3 = 2 := by
      rwa [Nat.div_div_eq_div_mul, mul_comm, ← pow_succ]
    have hrec : 2 ∈ Nat.digits 3 (m / 3) := two_mem_digits_of_div_mod k (m / 3) hm_div
    have hm0 : m ≠ 0 := by
      intro h0; subst h0; simp at hm_div
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hm0)]
    exact List.mem_cons_of_mem _ hrec

private lemma two_pow_totient_mod : 2 ^ 354294 ≡ 1 [MOD 531441] := by
  have hphi : Nat.totient (3 ^ 12) = 354294 := by
    rw [Nat.totient_prime_pow Nat.prime_three (by norm_num)]
    norm_num
  have h531 : 3 ^ 12 = 531441 := by norm_num
  rw [← h531, ← hphi]
  exact Nat.ModEq.pow_totient (by decide : Nat.Coprime 2 (3 ^ 12))

theorem OMA.solution :
    OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n hdig
  apply two_mem_digits_of_div_mod 11 (2 ^ n)
  have hmod : 2 ^ n ≡ 2 ^ (n % 354294) [MOD 531441] := by
    have hdiv : n = 354294 * (n / 354294) + n % 354294 := (Nat.div_add_mod n 354294).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul]
    have hpow : (2 ^ 354294) ^ (n / 354294) ≡ 1 ^ (n / 354294) [MOD 531441] :=
      two_pow_totient_mod.pow (n / 354294)
    simpa [one_pow, one_mul] using hpow.mul_right (2 ^ (n % 354294))
  have h531 : 531441 = 3 ^ 11 * 3 := by norm_num
  have heq : 2 ^ n % 531441 = 2 ^ (n % 354294) % 531441 := hmod
  have hlem : ∀ x : ℕ, (x / 3 ^ 11) % 3 = (x % 531441) / 3 ^ 11 := fun x => by
    rw [h531, Nat.mod_mul_right_div_self]
  rw [hlem (2 ^ n), heq, ← hlem (2 ^ (n % 354294))]
  exact hdig

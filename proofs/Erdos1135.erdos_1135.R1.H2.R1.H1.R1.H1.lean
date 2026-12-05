import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R1_H1_R1

open Function Finset

private lemma T_mod_two_pow {T : ℕ → ℕ}
    (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2) :
    ∀ (i m a b : ℕ), a % 2 ^ (i + m) = b % 2 ^ (i + m) →
      T^[i] a % 2 ^ m = T^[i] b % 2 ^ m := by
  intro i
  induction i with
  | zero =>
    intro m a b h
    simpa using h
  | succ i ih =>
    intro m a b h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    apply ih m (T a) (T b)
    have hpow : 2 ^ (i + 1 + m) = 2 * 2 ^ (i + m) := by
      rw [show i + 1 + m = (i + m) + 1 by omega, pow_succ, mul_comm]
    have hpar : a % 2 = b % 2 := by
      have hdvd : 2 ∣ 2 ^ (i + 1 + m) := dvd_pow_self 2 (by omega)
      have ha := Nat.mod_mod_of_dvd a hdvd
      have hb := Nat.mod_mod_of_dvd b hdvd
      omega
    rw [hT a, hT b]
    have hq : (a / 2) % 2 ^ (i + m) = (b / 2) % 2 ^ (i + m) := by
      have ha := Nat.mod_mul_right_div_self a 2 (2 ^ (i + m))
      have hb := Nat.mod_mul_right_div_self b 2 (2 ^ (i + m))
      rw [hpow] at h
      omega
    by_cases hp : a % 2 = 0
    · have hpb : b % 2 = 0 := by omega
      simp only [hp, hpb, ↓reduceIte]
      exact hq
    · have hpb : b % 2 ≠ 0 := by omega
      simp only [hp, hpb, ↓reduceIte]
      have ha3 : (3 * a + 1) / 2 = 3 * (a / 2) + 2 := by omega
      have hb3 : (3 * b + 1) / 2 = 3 * (b / 2) + 2 := by omega
      rw [ha3, hb3]
      rw [Nat.add_mod, Nat.mul_mod, hq, ← Nat.mul_mod, ← Nat.add_mod]

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H2_R1_H1_R1.H1 := by
  intro n k hk hlt
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  have hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2 := fun _ => rfl
  have heq : ((range k).filter fun i => T^[i] n % 2 = 1) =
      ((range k).filter fun i => T^[i] (n % 2 ^ 20) % 2 = 1) := by
    refine Finset.filter_congr fun i hi => ?_
    have hi_lt : i < 20 := lt_of_lt_of_le (Finset.mem_range.mp hi) hk
    have hmod_le : n % 2 ^ (i + 1) = (n % 2 ^ 20) % 2 ^ (i + 1) := by
      have hdvd : 2 ^ (i + 1) ∣ 2 ^ 20 := Nat.pow_dvd_pow 2 (by omega)
      exact (Nat.mod_mod_of_dvd n hdvd).symm
    have h1 := T_mod_two_pow hT i 1 n (n % 2 ^ 20) hmod_le
    simp only [pow_one] at h1
    rw [h1]
  simpa [T, heq] using hlt

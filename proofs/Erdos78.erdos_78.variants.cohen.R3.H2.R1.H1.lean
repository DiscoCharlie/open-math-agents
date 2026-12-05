import OMAReductions.R_Erdos78_erdos_78_variants_cohen_R3_H2_R1

private lemma noHomogeneousSet_mono {V : Type*} {G : SimpleGraph V} {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) (h : Erdos78.NoHomogeneousSet G m₁) : Erdos78.NoHomogeneousSet G m₂ :=
  ⟨h.1.mono hm, h.2.mono hm⟩

private lemma log2_div2_le_log3 {n : ℕ} (hn : 1 ≤ n) : Nat.log 2 n / 2 ≤ Nat.log 3 n := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc
    3 ^ (Nat.log 2 n / 2) ≤ 4 ^ (Nat.log 2 n / 2) := Nat.pow_le_pow_left (by norm_num) _
    _ = (2 ^ 2) ^ (Nat.log 2 n / 2) := by norm_num
    _ = 2 ^ (2 * (Nat.log 2 n / 2)) := by rw [← pow_mul]
    _ ≤ 2 ^ (Nat.log 2 n) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le _ 2)
    _ ≤ n := Nat.pow_log_le_self 2 (by omega)

private lemma iter_log2_le_iter_log3 {n : ℕ} (hn : 4 ≤ n) :
    (Nat.log 2 (Nat.log 2 n) - 1) / 2 ≤ Nat.log 3 (Nat.log 3 n) := by
  have hlog2_ge2 : 2 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hiter_ge1 : 1 ≤ Nat.log 2 (Nat.log 2 n) :=
    Nat.le_log_of_pow_le (by norm_num) (by omega)
  set k := (Nat.log 2 (Nat.log 2 n) - 1) / 2
  have hk_bound : 2 * k + 1 ≤ Nat.log 2 (Nat.log 2 n) := by omega
  have hpow2 : 2 * 3 ^ k ≤ Nat.log 2 n := by
    calc
      2 * 3 ^ k ≤ 2 * 4 ^ k := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by norm_num) k)
      _ = 2 * (2 ^ 2) ^ k := by norm_num
      _ = 2 ^ (2 * k + 1) := by rw [← pow_mul, pow_succ']
      _ ≤ 2 ^ (Nat.log 2 (Nat.log 2 n)) := Nat.pow_le_pow_right (by norm_num) hk_bound
      _ ≤ Nat.log 2 n := Nat.pow_log_le_self 2 (by omega)
  have h3k_le : 3 ^ k ≤ Nat.log 3 n := by
    have hdiv : 3 ^ k ≤ Nat.log 2 n / 2 := by omega
    exact hdiv.trans (log2_div2_le_log3 (by omega))
  exact Nat.le_log_of_pow_le (by norm_num) h3k_le

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_cohen_R3_H2_R1.H1 := by
  rintro ⟨C, adj, hpoly, N, hN⟩
  refine ⟨C + 1, Nat.succ_pos C, adj, hpoly, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max N 4, fun n hn => ?_⟩
  have h1 : n ≥ N := le_trans (le_max_left N 4) hn
  have h4 : 4 ≤ n := le_trans (le_max_right N 4) hn
  have hmono :
      2 ^ (((Nat.log 2 (Nat.log 2 n) - 1) / 2) ^ (C + 1)) ≤
        2 ^ (Nat.log 3 (Nat.log 3 n) ^ (C + 1)) :=
    Nat.pow_le_pow_right (by norm_num)
      (Nat.pow_le_pow_left (iter_log2_le_iter_log3 h4) (C + 1))
  exact noHomogeneousSet_mono hmono (hN n h1)

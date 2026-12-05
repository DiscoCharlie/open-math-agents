import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R2_H2_R1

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

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R2_H2_R1.H1 := by
  rintro ⟨C, adj, hpoly, N, hN⟩
  refine ⟨C + 1, Nat.succ_pos C, adj, hpoly, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have h1 : n ≥ N := le_trans (le_max_left N 1) hn
  have h2 : 1 ≤ n := le_trans (le_max_right N 1) hn
  exact noHomogeneousSet_mono
    (Nat.pow_le_pow_left (log2_div2_le_log3 h2) (C + 1)) (hN n h1)

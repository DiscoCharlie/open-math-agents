import OMAReductions.R_Erdos552_erdos_552_parts_ii_R3_H2_R1

private lemma nat_sub_sq_le_of_le_add_sqrt {a b n : ℕ} (h : a ≤ b + Nat.sqrt n) :
    (a - b) ^ 2 ≤ n := by
  have hsub : a - b ≤ Nat.sqrt n := by omega
  calc
    (a - b) ^ 2 = (a - b) * (a - b) := sq (a - b)
    _ ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hsub hsub
    _ ≤ n := Nat.sqrt_le n

theorem OMA.solution : OMA.R_Erdos552_erdos_552_parts_ii_R3_H2_R1.H1 := by
  intro hdyad k
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨n, hnN, hbound⟩ := hdyad k N
  refine ⟨n, ?_, hnN⟩
  have hk : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
  exact nat_sub_sq_le_of_le_add_sqrt (by omega)

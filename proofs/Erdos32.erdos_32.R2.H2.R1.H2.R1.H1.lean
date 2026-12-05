import OMAReductions.R_Erdos32_erdos_32_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos32_erdos_32_R2_H2_R1_H2_R1.H1 := by
  rintro ⟨B, hshell, ⟨K₀, _, hcov⟩, hdyad⟩
  refine ⟨B, hshell, ⟨K₀, hcov⟩, fun M _ => ?_⟩
  obtain ⟨K, hK⟩ := hdyad M
  refine ⟨K, fun k hk => ?_⟩
  have hle : M ≤ 2 ^ M := Nat.lt_two_pow_self.le
  exact le_trans (Nat.mul_le_mul_right _ hle) (hK k hk)

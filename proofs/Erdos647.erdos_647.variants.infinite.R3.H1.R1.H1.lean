import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R3_H1_R1

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_infinite_R3_H1_R1.H1 := by
  intro hge3 k
  apply Set.infinite_of_forall_exists_gt
  intro M
  by_cases hk1 : k ≤ 1
  · refine ⟨M + 1, fun j hj0 hjk => by omega, Nat.lt_succ_self M⟩
  by_cases hk2 : k = 2
  · obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes (M + 1)
    refine ⟨p + 1, fun j hj0 hjk => ?_, by omega⟩
    have hj1 : j = 1 := by omega
    subst hj1
    exact ⟨p, hp, by omega⟩
  · obtain ⟨n, hn, hchain⟩ := hge3 k (by omega) (M + 1)
    refine ⟨n, fun j hj0 hjk => ?_, by omega⟩
    obtain ⟨p, hp, hEq⟩ := hchain j hj0 hjk
    refine ⟨p, hp, ?_⟩
    have hmul : j * (p + 1) = j * p + j := by ring
    omega

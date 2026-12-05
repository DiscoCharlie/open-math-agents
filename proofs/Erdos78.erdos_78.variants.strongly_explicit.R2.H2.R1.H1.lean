import OMAReductions.R_Erdos78_erdos_78_variants_strongly_explicit_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R2_H2_R1.H1 := by
  rintro ⟨C, hC, adj, hadj, N, hN⟩
  refine ⟨C, hC, adj, hadj, N, fun n hn m hm => ?_⟩
  let m0 := (Nat.log 2 n + C - 1) / C
  have hm0_le : m0 ≤ m := by
    have h1 : C * m0 + (Nat.log 2 n + C - 1) % C = Nat.log 2 n + C - 1 :=
      Nat.div_add_mod (Nat.log 2 n + C - 1) C
    have hlt : C * m0 < C * (m + 1) := by
      have : C * (m + 1) = C * m + C := by ring
      omega
    have h2 : m0 < m + 1 := Nat.lt_of_mul_lt_mul_left hlt
    omega
  have hbase := hN n hn
  exact ⟨hbase.1.mono hm0_le, hbase.2.mono hm0_le⟩

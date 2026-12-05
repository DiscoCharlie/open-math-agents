import OMAReductions.R_Erdos39_erdos_39_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos39_erdos_39_R3_H2_R1.H1 := by
  intro A hdyad
  constructor
  · intro hfin
    obtain ⟨C, N₀, h0⟩ := hdyad 0
    let M := A.ncard
    let N := max N₀ ((C * M) ^ 4 + 1)
    have hN0 : N₀ ≤ N := le_max_left _ _
    have hbound := h0 N hN0
    have hcard : ((Set.Icc 1 N) ∩ A).ncard ≤ M :=
      Set.ncard_le_ncard Set.inter_subset_right hfin
    have h1 : N ^ 2 ≤ (C * M) ^ 8 := by
      have hpow : C ^ 8 * ((Set.Icc 1 N) ∩ A).ncard ^ 8 ≤ C ^ 8 * M ^ 8 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard 8)
      calc N ^ 2 = N ^ (2 ^ (0 + 2) - 2) := by norm_num
        _ ≤ C ^ (2 * 2 ^ (0 + 2)) * ((Set.Icc 1 N) ∩ A).ncard ^ (2 * 2 ^ (0 + 2)) := hbound
        _ = C ^ 8 * ((Set.Icc 1 N) ∩ A).ncard ^ 8 := by norm_num
        _ ≤ C ^ 8 * M ^ 8 := hpow
        _ = (C * M) ^ 8 := by ring
    have h2 : (C * M) ^ 4 + 1 ≤ N := le_max_right _ _
    have h3 : ((C * M) ^ 4 + 1) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left h2 2
    have h4 : (C * M) ^ 8 < ((C * M) ^ 4 + 1) ^ 2 := by
      have : ((C * M) ^ 4 + 1) ^ 2 = (C * M) ^ 8 + 2 * (C * M) ^ 4 + 1 := by ring
      omega
    omega
  · intro k hk
    let j := k
    have hle : k ≤ 2 ^ (j + 2) := by
      have h1 : k < 2 ^ k := Nat.lt_two_pow_self
      have h2 : 2 ^ k ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    obtain ⟨C, N₀, hN⟩ := hdyad j
    refine ⟨C, max N₀ 1, fun N hge => ?_⟩
    have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hge
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hge
    set m := 2 ^ (j + 2)
    have hm_pos : 0 < m := by positivity
    have hbase := hN N hN0
    have hexp : (k - 2) * m ≤ (m - 2) * k := by
      have : 2 ≤ m := by omega
      zify [hk.le, this]
      nlinarith
    have hpow : (N ^ (k - 2)) ^ m ≤ (C ^ (2 * k) * ((Set.Icc 1 N) ∩ A).ncard ^ (2 * k)) ^ m := by
      calc (N ^ (k - 2)) ^ m
          = N ^ ((k - 2) * m) := (pow_mul N (k - 2) m).symm
        _ ≤ N ^ ((m - 2) * k) := Nat.pow_le_pow_right hN1 hexp
        _ = (N ^ (m - 2)) ^ k := pow_mul N (m - 2) k
        _ ≤ (C ^ (2 * m) * ((Set.Icc 1 N) ∩ A).ncard ^ (2 * m)) ^ k :=
            Nat.pow_le_pow_left hbase k
        _ = (C ^ (2 * k) * ((Set.Icc 1 N) ∩ A).ncard ^ (2 * k)) ^ m := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
            congr 1 <;> congr 1 <;> ring
    exact le_of_pow_le_pow_left₀ hm_pos.ne' (Nat.zero_le _) hpow

import OMAReductions.R_Erdos564_erdos_564_R2_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨C, K, hC, hK⟩
  refine ⟨C, K, hC, fun k hk m h3 => ?_⟩
  have hkm : k ≤ m := by
    obtain ⟨S, hSc, _⟩ := h3 (fun _ => 0)
    have hle : S.card ≤ Fintype.card (Fin m) := Finset.card_le_univ S
    simpa [hSc, Fintype.card_fin] using hle
  let l := (k + C - 1) / C
  refine ⟨l, ?_, fun f => ?_⟩
  · have h1 : C * l + (k + C - 1) % C = k + C - 1 := Nat.div_add_mod (k + C - 1) C
    have h2 : (k + C - 1) % C < C := Nat.mod_lt _ (by omega)
    omega
  · obtain ⟨S, hCS, b, hb⟩ := hK k hk m hkm h3 f
    refine ⟨S, ?_, b, hb⟩
    have h1 : C * l + (k + C - 1) % C = k + C - 1 := Nat.div_add_mod (k + C - 1) C
    have hlt : C * l < C * (S.card + 1) := by
      have : C * (S.card + 1) = C * S.card + C := by ring
      omega
    have hkl : l < S.card + 1 := Nat.lt_of_mul_lt_mul_left hlt
    omega

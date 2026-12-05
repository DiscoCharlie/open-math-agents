import OMAReductions.R_Erdos28_erdos_28_R1_H1_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos28_erdos_28_R1_H1_R1_H2_R1.H1 := by
  intro d T hcov
  constructor
  · rcases hcov 0 (Nat.zero_le d) with ⟨a, ha, b, _, hab⟩
    have ha0 : a = 0 := by omega
    rwa [← ha0]
  · have hsub : Finset.Iic d ⊆ (T ×ˢ T).image (fun p => p.1 + p.2) := by
      intro n hn
      rw [Finset.mem_Iic] at hn
      rcases hcov n hn with ⟨a, ha, b, hb, hab⟩
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
    have hcard := Finset.card_le_card hsub
    have himg : ((T ×ˢ T).image (fun p => p.1 + p.2)).card ≤ (T ×ˢ T).card := Finset.card_image_le
    have hprod : (T ×ˢ T).card = T.card ^ 2 := by rw [Finset.card_product, sq]
    have hiic : (Finset.Iic d).card = d + 1 := Nat.card_Iic d
    omega

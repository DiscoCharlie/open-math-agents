import OMAReductions.R_Erdos28_erdos_28_R1_H1_R3_H2_R1

open Finset

theorem OMA.solution :
    OMA.R_Erdos28_erdos_28_R1_H1_R3_H2_R1.H1 := by
  intro L S hcov
  constructor
  · rcases hcov 0 (Nat.zero_le L) with ⟨a, ha, b, _, hab⟩
    have ha0 : a = 0 := by omega
    rwa [← ha0]
  · have hsub : Finset.Iic L ⊆ (S ×ˢ S).image (fun p => p.1 + p.2) := by
      intro n hn
      rw [Finset.mem_Iic] at hn
      rcases hcov n hn with ⟨a, ha, b, hb, hab⟩
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
    have hcard := Finset.card_le_card hsub
    have himg : ((S ×ˢ S).image (fun p => p.1 + p.2)).card ≤ (S ×ˢ S).card := Finset.card_image_le
    have hprod : (S ×ˢ S).card = S.card ^ 2 := by rw [Finset.card_product, sq]
    have hiic : (Finset.Iic L).card = L + 1 := Nat.card_Iic L
    omega

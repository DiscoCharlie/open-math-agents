import OMAReductions.R_Erdos28_erdos_28_R1_H1_R2_H2_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro m F B hm
  dsimp only
  intro hbas
  have hcov : ∀ r < m, ∃ a ∈ F, ∃ b ∈ F, a + b = r := by
    intro r hr
    rcases hbas r with ⟨a, ha, b, hb, hab⟩
    have ham : a < m := by omega
    have hbm : b < m := by omega
    have haF : a ∈ F := by simpa [Nat.mod_eq_of_lt ham] using ha.1
    have hbF : b ∈ F := by simpa [Nat.mod_eq_of_lt hbm] using hb.1
    exact ⟨a, haF, b, hbF, hab⟩
  rcases hbas 0 with ⟨a, ha, b, hb, hab⟩
  have ha0 : a = 0 := by omega
  subst ha0
  have h0F : 0 ∈ F := by simpa [Nat.zero_mod] using ha.1
  have h0B : 0 ∈ B := by simpa [Nat.zero_div] using ha.2
  have hsq : m ≤ F.card ^ 2 := by
    have hsub : range m ⊆ (F ×ˢ F).image (fun p : ℕ × ℕ => p.1 + p.2) := by
      intro r hr
      rcases hcov r (Finset.mem_range.mp hr) with ⟨x, hx, y, hy, hxy⟩
      exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
    calc m = (range m).card := (Finset.card_range m).symm
      _ ≤ ((F ×ˢ F).image (fun p : ℕ × ℕ => p.1 + p.2)).card := Finset.card_le_card hsub
      _ ≤ (F ×ˢ F).card := Finset.card_image_le
      _ = F.card ^ 2 := by rw [Finset.card_product, sq]
  exact ⟨h0F, h0B, hcov, hsq⟩

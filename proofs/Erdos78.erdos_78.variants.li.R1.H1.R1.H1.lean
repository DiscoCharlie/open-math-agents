import OMAReductions.R_Erdos78_erdos_78_variants_li_R1_H1_R1

open Filter

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1.H1 := by
  rintro ⟨D, W₀, _, f, hf, hW⟩
  refine ⟨D, f, hf, eventually_atTop.mpr ⟨W₀, fun w hw A B hAbound hBbound hAcard hBcard c => ?_⟩⟩
  obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hAcard
  obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq hBcard
  obtain ⟨u, hu, v, hv, hval⟩ := hW w hw A' B'
    (fun a ha => hAbound a (hA'sub ha))
    (fun b hb => hBbound b (hB'sub hb))
    hA'card hB'card c
  exact ⟨u, hA'sub hu, v, hB'sub hv, hval⟩

import OMAReductions.R_Erdos564_erdos_564_R1_H1_R3_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R1_H1_R3_H2_R1.H1 := by
  rintro ⟨d, K, hd, _, hK⟩
  refine ⟨d, by omega, eventually_atTop.mpr ⟨K, fun k hk => ?_⟩⟩
  intro hall
  obtain ⟨f, hf⟩ := hK k hk
  obtain ⟨S, hSc, b, hSb⟩ := hall f
  obtain ⟨e, heS, he3, hne⟩ := hf S hSc b
  exact hne (hSb e heS he3)

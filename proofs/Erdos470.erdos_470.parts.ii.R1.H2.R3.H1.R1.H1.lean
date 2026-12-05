import OMAReductions.R_Erdos470_erdos_470_parts_ii_R1_H2_R3_H1_R1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R3_H1_R1.H1 := by
  rintro ⟨M, hM3, hM⟩
  refine ⟨M, fun p q hp hq hMp hpq hcons => ?_⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  obtain ⟨a, rfl⟩ := hp_odd
  obtain ⟨b, rfl⟩ := hq_odd
  let g := b - a
  have hg1 : 1 ≤ g := by omega
  have hq_eq : 2 * b + 1 = (2 * a + 1) + 2 * g := by omega
  have hdiff : (2 * b + 1) - (2 * a + 1) = 2 * g := by omega
  by_cases hg : g = 1
  · rw [hdiff, hg]
    norm_num
  · have hg2 : 2 ≤ g := by omega
    have hbound := hM (2 * a + 1) g hp (hq_eq ▸ hq) hMp hg2 (by simpa [← hq_eq] using hcons)
    rw [hdiff]
    have hrewrite : 6 * (2 * g) * (2 * g - 2) = 24 * g * (g - 1) := by
      have : 2 * g - 2 = 2 * (g - 1) := by omega
      rw [this]
      ring
    rw [hrewrite]
    exact hbound

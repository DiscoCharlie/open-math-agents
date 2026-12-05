import OMAReductions.R_Erdos120_erdos_120_R1_H2_R1_H1_R1

open Filter Topology

theorem OMA.solution :
    OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R1.H1 := by
  intro a hanti hpos hnt
  rw [Metric.tendsto_atTop] at hnt
  push_neg at hnt
  rcases hnt with ⟨δ, hδ, hfreq⟩
  refine ⟨δ, hδ, fun N => ?_⟩
  rcases hfreq N with ⟨n, hn, hdist⟩
  refine ⟨n, hn, ?_⟩
  rw [Real.dist_eq] at hdist
  have hlt1 : a (n + 1) / a n < 1 := (div_lt_one (hpos n)).mpr (hanti (Nat.lt_succ_self n))
  have habs : |a (n + 1) / a n - 1| = 1 - a (n + 1) / a n := by
    rw [abs_of_neg (by linarith)]
    ring
  rw [habs] at hdist
  have hrat : a (n + 1) / a n ≤ 1 - δ := by linarith
  exact (div_le_iff₀ (hpos n)).mp hrat

import OMAReductions.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R2_H2_R1

open Finset EuclideanGeometry in
theorem OMA.solution :
    OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R2_H2_R1.H1 := by
  intro hdyad M
  match M with
  | 0 => exact ⟨0, fun _ _ => by simp⟩
  | 1 =>
    refine ⟨0, fun n _ => ?_⟩
    simpa using Erdos661.erdos_661.variants.le_minimalDistinctDistances n
  | M + 2 =>
    obtain ⟨N, hN⟩ := hdyad (M + 1)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨A, B, hA, hB, hdisj, hbound⟩ := hN n hn
    have hinf : Erdos661.minimalCrossDistances ℝ² n ≤ #(Erdos661.crossDistanceSet A B) :=
      Nat.sInf_le ⟨A, B, hA, hB, hdisj, rfl⟩
    have hM_le : M + 2 ≤ 2 ^ (M + 2) := Nat.le_of_lt (Nat.lt_two_pow_self (n := M + 2))
    exact (Nat.mul_le_mul hM_le hinf).trans hbound

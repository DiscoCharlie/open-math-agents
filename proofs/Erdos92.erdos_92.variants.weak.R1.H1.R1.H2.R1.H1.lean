import OMAReductions.R_Erdos92_erdos_92_variants_weak_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos92_erdos_92_variants_weak_R1_H1_R1_H2_R1.H1 := by
  intro F K _ _ _ _ _ _ _ _
  haveI : IsScalarTower ℚ F K :=
    IsScalarTower.of_algebraMap_eq (fun q => by
      simpa using (map_ratCast (algebraMap F K) q).symm)
  have hmul : Module.finrank ℚ F * Module.finrank F K = Module.finrank ℚ K :=
    Module.finrank_mul_finrank ℚ F K
  have hquad : Module.finrank F K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two F K
  have hK : Module.finrank ℚ K = 2 * Module.finrank ℚ F := by
    rw [← hmul, hquad, mul_comm]
  have hFpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  refine ⟨hK, ⟨Module.finrank ℚ F, by omega⟩, by omega⟩

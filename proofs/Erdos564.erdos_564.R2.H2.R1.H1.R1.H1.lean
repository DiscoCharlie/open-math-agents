import OMAReductions.R_Erdos564_erdos_564_R2_H2_R1_H1_R1

open Filter Combinatorics

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R2_H2_R1_H1_R1.H1 := by
  rintro ⟨D, N, hD, _, hN⟩
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  refine ⟨1 / (D : ℝ), by positivity, eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  let k := (n + D - 1) / D
  refine ⟨k, ?_, fun f => ?_⟩
  · have hmul : n ≤ D * k := by
      have h1 : n + D - 1 = D * k + (n + D - 1) % D := (Nat.div_add_mod (n + D - 1) D).symm
      have h2 : (n + D - 1) % D < D := Nat.mod_lt _ (by omega)
      omega
    have hmulR : (n : ℝ) ≤ (D : ℝ) * (k : ℝ) := by exact_mod_cast hmul
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hDpos]
    linarith
  · obtain ⟨S, hDS, b, hb⟩ := hN n hn f
    refine ⟨S, ?_, b, hb⟩
    have h1 : D * k + (n + D - 1) % D = n + D - 1 := Nat.div_add_mod (n + D - 1) D
    have hlt : D * k < D * (S.card + 1) := by
      have : D * (S.card + 1) = D * S.card + D := by ring
      omega
    have hkl : k < S.card + 1 := Nat.lt_of_mul_lt_mul_left hlt
    omega

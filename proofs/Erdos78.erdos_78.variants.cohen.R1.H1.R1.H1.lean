import OMAReductions.R_Erdos78_erdos_78_variants_cohen_R1_H1_R1

open Filter Real

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_cohen_R1_H1_R1.H1 := by
  rintro ⟨D, N, hD, _, f, hf, hN⟩
  refine ⟨(D : ℝ), by exact_mod_cast (by omega : 0 < D), f, hf,
    eventually_atTop.mpr ⟨N, fun n hn A B hA hB b => ?_⟩⟩
  have hA' : (2 : ℝ) ^ (log (log n)) ^ D ≤ (A.card : ℝ) := by
    have h1 := Nat.le_ceil ((2 : ℝ) ^ (log (log n)) ^ (D : ℝ))
    have h2 : (⌈(2 : ℝ) ^ (log (log n)) ^ (D : ℝ)⌉₊ : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA
    rw [Real.rpow_natCast] at h1 h2
    exact le_trans h1 h2
  have hB' : (2 : ℝ) ^ (log (log n)) ^ D ≤ (B.card : ℝ) := by
    have h1 := Nat.le_ceil ((2 : ℝ) ^ (log (log n)) ^ (D : ℝ))
    have h2 : (⌈(2 : ℝ) ^ (log (log n)) ^ (D : ℝ)⌉₊ : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB
    rw [Real.rpow_natCast] at h1 h2
    exact le_trans h1 h2
  exact hN n hn A B hA' hB' b

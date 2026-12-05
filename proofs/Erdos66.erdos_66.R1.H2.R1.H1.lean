import OMAReductions.R_Erdos66_erdos_66_R1_H2_R1

/-!
# Proof of `Erdos66.erdos_66.R1.H2.R1.H1`

Discharges `n = 0` and `n = 1` via `Real.log_zero` and `Real.log_one`, and casts `D : ℕ` to `ℝ`.
-/

theorem OMA.solution : OMA.R_Erdos66_erdos_66_R1_H2_R1.H1 := by
  rintro ⟨a, ha, D, e, he_nonneg, he_lim, hN⟩
  refine ⟨a, ha, (D : ℝ), Nat.cast_nonneg D, e, he_lim, fun N => ?_⟩
  obtain ⟨S, hS_sub, hpref, hconv⟩ := hN N
  refine ⟨S, hS_sub, fun n hn => ⟨hpref n hn, ?_⟩⟩
  by_cases hn2 : 2 ≤ n
  · exact hconv n hn hn2
  · have h01 : n = 0 ∨ n = 1 := by omega
    rcases h01 with rfl | rfl
    · simpa using he_nonneg 0
    · simpa using he_nonneg 1

import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos687_erdos_687_parts_iii_R3_H2_R1_H2_R1.H1 := by
  intro ε x b hε hx2
  dsimp only
  intro hlt
  have hy2 : 2 ≤ ⌈(x : ℝ) ^ (1 + ε)⌉₊ := by
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
    have hx2R : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
    have hrpow : (x : ℝ) ^ (1 : ℝ) ≤ (x : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [Real.rpow_one] at hrpow
    have hceil : (2 : ℝ) ≤ (⌈(x : ℝ) ^ (1 + ε)⌉₊ : ℝ) :=
      le_trans (le_trans hx2R hrpow) (Nat.le_ceil _)
    exact_mod_cast hceil
  have hb2 : 2 ≤ b := by
    by_contra hlt2
    have hcases : b = 0 ∨ b = 1 := by omega
    rcases hcases with rfl | rfl
    · simp at hlt
    · have h1 : 1 ≤ ⌈(x : ℝ) ^ (1 + ε)⌉₊ ^ 19 := Nat.one_le_pow 19 _ (by omega)
      simp only [one_pow] at hlt
      omega
  have hP2 : 2 ≤ primorial x := by
    have h2dvd : 2 ∣ primorial x := Nat.prime_two.dvd_primorial_iff.mpr hx2
    have hPpos : 0 < primorial x := primorial_pos x
    exact Nat.le_of_dvd hPpos h2dvd
  exact ⟨hy2, hb2, hP2⟩

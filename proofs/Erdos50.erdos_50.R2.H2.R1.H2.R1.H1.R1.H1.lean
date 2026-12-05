import OMAReductions.R_Erdos50_erdos_50_R2_H2_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro q M hx hM0 h2M hcop
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM0 h2M
  have hden_ne1 : q.den ≠ 1 := by
    intro h1
    have hq_eq : (q : ℝ) = (q.num : ℝ) := by
      rw [Rat.cast_def, h1, Nat.cast_one, div_one]
    rw [hq_eq] at hx
    have hgt0 : (0 : ℤ) < q.num := by
      have : (0 : ℝ) < (q.num : ℝ) := by linarith [hx.1]
      exact_mod_cast this
    have hlt1 : q.num < (1 : ℤ) := by
      have : (q.num : ℝ) < (1 : ℝ) := hx.2
      exact_mod_cast this
    omega
  have hnot2 : ¬ 2 ∣ q.den := by
    intro h2d
    have hdvd : 2 ∣ Nat.gcd q.den M := Nat.dvd_gcd h2d h2M
    rw [hcop.gcd_eq_one] at hdvd
    omega
  have hodd : Odd q.den := Nat.not_even_iff_odd.mp (fun ⟨k, hk⟩ => hnot2 ⟨k, by omega⟩)
  have hpos : 0 < q.den := q.den_pos
  have hge3 : 3 ≤ q.den := by
    rcases hodd with ⟨k, hk⟩
    omega
  exact ⟨hodd, hge3, hM2⟩

import OMAReductions.R_Erdos99_erdos_99_R1_H2_R1_H2_R1

open Metric

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R1_H2_R1_H2_R1.H1 := by
  intro n A hn hcard hsep hunit hcap htri
  constructor
  · obtain ⟨p, hp, q, hq, hpq⟩ := hunit
    have hcard_er : 1 ≤ ((A.erase p).erase q).card := by
      have h1 : (A.erase p).card = n - 1 := by
        rw [Finset.card_erase_of_mem hp, hcard]
      by_cases hqp : q ∈ A.erase p
      · rw [Finset.card_erase_of_mem hqp, h1]; omega
      · rw [Finset.erase_eq_of_notMem hqp, h1]; omega
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < ((A.erase p).erase q).card)
    have hrq : r ≠ q := Finset.ne_of_mem_erase hr
    have hr1 : r ∈ A.erase p := Finset.mem_of_mem_erase hr
    have hrp : r ≠ p := Finset.ne_of_mem_erase hr1
    have hrA : r ∈ A := Finset.mem_of_mem_erase hr1
    have hqr_ge : 1 ≤ dist q r := hsep q hq r hrA hrq.symm
    have hpr_ge : 1 ≤ dist p r := hsep p hp r hrA hrp.symm
    have hgt : 1 < dist q r ∨ 1 < dist p r := by
      by_contra hnot
      push Not at hnot
      exact htri ⟨p, hp, q, hq, r, hrA, hpq, le_antisymm hnot.1 hqr_ge, le_antisymm hnot.2 hpr_ge⟩
    have hbdd : Bornology.IsBounded (A : Set (EuclideanSpace ℝ (Fin 2))) := A.finite_toSet.isBounded
    rcases hgt with hlt | hlt
    · exact lt_of_lt_of_le hlt (Metric.dist_le_diam_of_mem hbdd hq hrA)
    · exact lt_of_lt_of_le hlt (Metric.dist_le_diam_of_mem hbdd hp hrA)
  · have hnn : 0 ≤ diam (A : Set (EuclideanSpace ℝ (Fin 2))) := Metric.diam_nonneg
    have hsq : diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 ≤ (2 * Real.sqrt n) ^ 2 :=
      pow_le_pow_left₀ hnn hcap 2
    have hsqrt : (2 * Real.sqrt n) ^ 2 = 4 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
    linarith

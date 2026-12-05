import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R2_H1_R1

open Finset
open scoped Classical

theorem OMA.solution :
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R2_H1_R1.H1 := by
  intro n D hev
  dsimp only
  have hsub : (Icc 3 D).filter (fun d => Nat.Coprime d n ∧ Squarefree d) ⊆
      (Icc 1 D).filter (fun d => Nat.Coprime d n) := by
    intro d hd
    simp only [mem_filter, mem_Icc] at hd ⊢
    exact ⟨⟨by omega, hd.1.2⟩, hd.2.1⟩
  rw [← Finset.sum_subset hsub]
  intro d hd hnot
  simp only [mem_filter, mem_Icc] at hd hnot
  have hne2 : d ≠ 2 := by
    intro h2
    subst h2
    rcases hev with ⟨k, hk⟩
    have hdvd : 2 ∣ n := ⟨k, by omega⟩
    have h1 : 2 ∣ 1 := by
      rw [← hd.2.gcd_eq_one]
      exact Nat.dvd_gcd (dvd_refl 2) hdvd
    omega
  by_cases hd1 : d = 1
  · subst hd1
    simp
  · have hnsf : ¬ Squarefree d := by
      intro hsf
      exact hnot ⟨⟨by omega, hd.1.2⟩, hd.2, hsf⟩
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf]
    simp

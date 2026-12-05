import OMAReductions.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R1_H1_R1_H1_R1

open Polynomial

private lemma nat_eq_of_testBit_lt {d u v : ℕ} (hu : u < 2 ^ d) (hv : v < 2 ^ d)
    (h : ∀ i < d, u.testBit i = v.testBit i) : u = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < d
  · exact h i hi
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) (le_of_not_gt hi))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (le_of_not_gt hi)))]

theorem OMA.solution :
    OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R1_H1_R1_H1_R1.H1 := by
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  intro j u v hu hv huv hzero
  let d : ℕ := 3 ^ j
  have hd : 1 ≤ d := Nat.one_le_pow j 3 (by norm_num)
  let f : (ZMod 13)[X] := X ^ d - C 2
  let P : ℕ → (ZMod 13)[X] := fun w =>
    ∑ i ∈ Finset.range d, if w.testBit i then (X : (ZMod 13)[X]) ^ i else 0
  have hP_coeff : ∀ (w k : ℕ), (P w).coeff k = if k < d ∧ w.testBit k then 1 else 0 := by
    intro w k
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ i ∈ Finset.range d,
        (if w.testBit i then (X : (ZMod 13)[X]) ^ i else 0).coeff k =
          if i = k then (if w.testBit i then (1 : ZMod 13) else 0) else 0 := by
      intro i _
      split_ifs with h1 h2 h3
      · subst h2; simp
      · simp [Polynomial.coeff_X_pow, Ne.symm h2]
      · simp
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hk : k < d
    · simp [Finset.mem_range.mpr hk, hk]
    · simp [Finset.mem_range, hk]
  have hdiff_ne : P u - P v ≠ 0 := by
    intro heq
    have hpu : P u = P v := sub_eq_zero.mp heq
    apply huv
    apply nat_eq_of_testBit_lt hu hv
    intro i hi
    have hid : i < d := hi
    have hc := congrArg (fun q : (ZMod 13)[X] => q.coeff i) hpu
    rw [hP_coeff, hP_coeff] at hc
    simp only [hid, true_and] at hc
    cases hbu : u.testBit i <;> cases hbv : v.testBit i
    · rfl
    · rw [hbu, hbv] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc; exact absurd hc zero_ne_one
    · rw [hbu, hbv] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc; exact absurd hc one_ne_zero
    · rfl
  have hdiff_deg : (P u - P v).natDegree < d := by
    by_contra hge
    push_neg at hge
    have hlc : (P u - P v).leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, Polynomial.coeff_sub, hP_coeff, hP_coeff]
      have hnot : ¬ (P u - P v).natDegree < d := not_lt.mpr hge
      simp [hnot]
    exact Polynomial.leadingCoeff_ne_zero.mpr hdiff_ne hlc
  have hf_deg : f.natDegree = d := Polynomial.natDegree_X_pow_sub_C
  have hdvd : f ∣ P u - P v := AdjoinRoot.mk_eq_zero.mp hzero
  have hle : f.natDegree ≤ (P u - P v).natDegree := Polynomial.natDegree_le_of_dvd hdvd hdiff_ne
  omega

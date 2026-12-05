import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R2

open CollatzConjecture

private def cStep (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private lemma cStep_eq_iter (x : ℕ) :
    ∃ k : ℕ, collatzStep^[k] x = cStep x := by
  dsimp only [cStep]
  by_cases hx : x % 2 = 0
  · refine ⟨1, ?_⟩
    have hev : Even x := Nat.even_iff.mpr hx
    simp [collatzStep, hev, hx]
  · refine ⟨2, ?_⟩
    have hnev : ¬ Even x := fun h => hx (Nat.even_iff.mp h)
    have hev2 : Even (3 * x + 1) := Nat.even_iff.mpr (by omega)
    simp [Function.iterate_succ_apply', collatzStep, hnev, hev2, hx]

private lemma iter_of_cStep {x n : ℕ} (h : ∃ j : ℕ, collatzStep^[j] (cStep x) < n) :
    ∃ i : ℕ, collatzStep^[i] x < n := by
  rcases h with ⟨j, hj⟩
  rcases cStep_eq_iter x with ⟨k, hk⟩
  refine ⟨j + k, ?_⟩
  rw [Function.iterate_add_apply, hk]
  exact hj

private def dropsC : ℕ → ℕ → ℕ → Bool
  | 0, x, n => decide (x < n)
  | fuel + 1, x, n =>
    if x < n then true
    else
      let x1 := cStep x
      if x1 < n then true
      else
        let x2 := cStep x1
        if x2 < n then true
        else
          let x3 := cStep x2
          if x3 < n then true
          else dropsC fuel (cStep x3) n

private lemma dropsC_sound : ∀ (fuel x n : ℕ), dropsC fuel x n = true →
    ∃ i : ℕ, collatzStep^[i] x < n
  | 0, x, n, h => ⟨0, by simpa [dropsC] using h⟩
  | fuel + 1, x, n, h => by
    dsimp only [dropsC] at h
    split_ifs at h with h0 h1 h2 h3
    · exact ⟨0, h0⟩
    · exact iter_of_cStep ⟨0, h1⟩
    · exact iter_of_cStep (iter_of_cStep ⟨0, h2⟩)
    · exact iter_of_cStep (iter_of_cStep (iter_of_cStep ⟨0, h3⟩))
    · exact iter_of_cStep (iter_of_cStep (iter_of_cStep (iter_of_cStep (dropsC_sound fuel _ n h))))

private def L10 : List ℕ := [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023]

private def checkBlock (k : ℕ) : Bool :=
  L10.all fun r0 =>
    let n := 1024 * k + r0
    decide (n < 600000 ∨ 645423 ≤ n) || dropsC 46 n n

private def checkChunk (base count : ℕ) : Bool :=
  (List.range count).all fun i => checkBlock (base + i)

private lemma chk0 : checkChunk 585 8 = true := by decide
private lemma chk1 : checkChunk 593 8 = true := by decide
private lemma chk2 : checkChunk 601 8 = true := by decide
private lemma chk3 : checkChunk 609 8 = true := by decide
private lemma chk4 : checkChunk 617 8 = true := by decide
private lemma chk5 : checkChunk 625 6 = true := by decide

private lemma checkBlock_true (k : ℕ) (hlo : 585 ≤ k) (hhi : k < 631) :
    checkBlock k = true := by
  by_cases h0 : k < 593
  · have := List.all_eq_true.mp chk0 (k - 585) (List.mem_range.mpr (by omega))
    simpa [show 585 + (k - 585) = k by omega] using this
  · by_cases h1 : k < 601
    · have := List.all_eq_true.mp chk1 (k - 593) (List.mem_range.mpr (by omega))
      simpa [show 593 + (k - 593) = k by omega] using this
    · by_cases h2 : k < 609
      · have := List.all_eq_true.mp chk2 (k - 601) (List.mem_range.mpr (by omega))
        simpa [show 601 + (k - 601) = k by omega] using this
      · by_cases h3 : k < 617
        · have := List.all_eq_true.mp chk3 (k - 609) (List.mem_range.mpr (by omega))
          simpa [show 609 + (k - 609) = k by omega] using this
        · by_cases h4 : k < 625
          · have := List.all_eq_true.mp chk4 (k - 617) (List.mem_range.mpr (by omega))
            simpa [show 617 + (k - 617) = k by omega] using this
          · have := List.all_eq_true.mp chk5 (k - 625) (List.mem_range.mpr (by omega))
            simpa [show 625 + (k - 625) = k by omega] using this

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R2.H1 := by
  intro n hlo hhi h10 _h13
  have hk_lo : 585 ≤ n / 1024 := by omega
  have hk_hi : n / 1024 < 631 := by omega
  have hblk := checkBlock_true (n / 1024) hk_lo hk_hi
  have hitem := List.all_eq_true.mp hblk (n % 1024) h10
  have hdecomp : 1024 * (n / 1024) + n % 1024 = n := Nat.div_add_mod n 1024
  dsimp only at hitem
  rw [hdecomp] at hitem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hitem
  rcases hitem with hout | hdrop
  · omega
  · exact dropsC_sound 46 n n hdrop

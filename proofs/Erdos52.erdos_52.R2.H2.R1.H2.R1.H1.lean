import OMAReductions.R_Erdos52_erdos_52_R2_H2_R1_H2_R1

open scoped Pointwise

private lemma sumset_card_lower (A : Finset ℤ) (hA : A.Nonempty) :
    2 * A.card - 1 ≤ (A + A).card := by
  let a0 := A.min' hA
  let a1 := A.max' hA
  have ha0 : a0 ∈ A := A.min'_mem hA
  have ha1 : a1 ∈ A := A.max'_mem hA
  let S1 : Finset ℤ := A.image (fun x => a0 + x)
  let S2 : Finset ℤ := (A.erase a0).image (fun x => x + a1)
  have hS1_sub : S1 ⊆ A + A := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.add_mem_add ha0 hx
  have hS2_sub : S2 ⊆ A + A := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.add_mem_add (Finset.mem_of_mem_erase hx) ha1
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.mp hy1 with ⟨x1, hx1, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨x2, hx2, hEq⟩
    have hx1_le : x1 ≤ a1 := A.le_max' x1 hx1
    have ha0_le : a0 ≤ x2 := A.min'_le x2 (Finset.mem_of_mem_erase hx2)
    have hne : x2 ≠ a0 := Finset.ne_of_mem_erase hx2
    omega
  have hcard1 : S1.card = A.card :=
    Finset.card_image_of_injective A (fun _ _ h => add_left_cancel h)
  have hcard2 : S2.card = A.card - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h),
      Finset.card_erase_of_mem ha0]
  have hunion : (S1 ∪ S2).card ≤ (A + A).card :=
    Finset.card_le_card (Finset.union_subset hS1_sub hS2_sub)
  rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2] at hunion
  have hpos : 1 ≤ A.card := hA.card_pos
  omega

theorem OMA.solution : OMA.R_Erdos52_erdos_52_R2_H2_R1_H2_R1.H1 := by
  intro hdyad k hk
  let j := k
  set m := 2 ^ (j + 2)
  have hkm : k ≤ m := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ k ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hm_pos : 0 < m := by positivity
  have hk_pos : 0 < k := by omega
  obtain ⟨K, M, hM2, hM⟩ := hdyad j
  refine ⟨K, M, by omega, fun A hA2 hlt => ?_⟩
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hsum : 2 * A.card - 1 ≤ (A + A).card := sumset_card_lower A hne
  have hA1 : 1 ≤ A.card := by omega
  -- Lift (M * max)^k < A.card^(2k-2) to exponent m ≥ k
  have hlt_m : (M * max (A + A).card (A * A).card) ^ m < A.card ^ (2 * m - 2) := by
    have hpow1 : ((M * max (A + A).card (A * A).card) ^ k) ^ m < (A.card ^ (2 * k - 2)) ^ m :=
      Nat.pow_lt_pow_left hlt hm_pos.ne'
    have hexp : (2 * k - 2) * m ≤ (2 * m - 2) * k := by
      have : 2 ≤ 2 * k := by omega
      have : 2 ≤ 2 * m := by omega
      zify [‹2 ≤ 2 * k›, ‹2 ≤ 2 * m›]
      nlinarith
    have hpow2 : (A.card ^ (2 * k - 2)) ^ m ≤ (A.card ^ (2 * m - 2)) ^ k := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right hA1 hexp
    have hpow3 : ((M * max (A + A).card (A * A).card) ^ m) ^ k < (A.card ^ (2 * m - 2)) ^ k := by
      have hcomm : ((M * max (A + A).card (A * A).card) ^ m) ^ k =
          ((M * max (A + A).card (A * A).card) ^ k) ^ m := by
        rw [← pow_mul, ← pow_mul, mul_comm m k]
      exact lt_of_lt_of_le (hcomm ▸ hpow1) hpow2
    exact lt_of_pow_lt_pow_left₀ k (Nat.zero_le _) hpow3
  -- Deduce M < A.card and 3 ≤ A.card from hlt_m and A.card ≤ max
  have hle_max : A.card ≤ max (A + A).card (A * A).card :=
    le_trans (by omega) (le_max_left _ _)
  have hMA : (M * A.card) ^ m < A.card ^ (2 * m - 2) :=
    lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul_left M hle_max) m) hlt_m
  have hMlt : M < A.card := by
    have h1 : M ^ m * A.card ^ m < A.card ^ (m - 2) * A.card ^ m := by
      rw [← mul_pow, ← pow_add, show m - 2 + m = 2 * m - 2 by omega]
      exact hMA
    have h2 : M ^ m < A.card ^ (m - 2) := Nat.lt_of_mul_lt_mul_right h1
    have h3 : M ^ (m - 2) ≤ M ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    exact lt_of_pow_lt_pow_left₀ (m - 2) (Nat.zero_le _) (lt_of_le_of_lt h3 h2)
  have hA3 : 3 ≤ A.card := by omega
  obtain ⟨I, a, d, hd, hI, hcard_m⟩ := hM A hA3 hMlt hsum hlt_m
  refine ⟨I, a, d, hd, hI, ?_⟩
  have hexp2 : (2 * k - 1) * m ≤ (2 * m - 1) * k := by
    have h1 : 1 ≤ 2 * k := by omega
    have h2 : 1 ≤ 2 * m := by omega
    zify [h1, h2]
    nlinarith
  have hpowI : (A.card ^ (2 * k - 1)) ^ m ≤ ((I.card ^ 2) ^ k) ^ m := by
    calc (A.card ^ (2 * k - 1)) ^ m
        = A.card ^ ((2 * k - 1) * m) := (pow_mul _ _ _).symm
      _ ≤ A.card ^ ((2 * m - 1) * k) := Nat.pow_le_pow_right hA1 hexp2
      _ = (A.card ^ (2 * m - 1)) ^ k := pow_mul _ _ _
      _ ≤ ((I.card ^ 2) ^ m) ^ k := Nat.pow_le_pow_left hcard_m k
      _ = ((I.card ^ 2) ^ k) ^ m := by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  exact le_of_pow_le_pow_left₀ hm_pos.ne' (Nat.zero_le _) hpowI

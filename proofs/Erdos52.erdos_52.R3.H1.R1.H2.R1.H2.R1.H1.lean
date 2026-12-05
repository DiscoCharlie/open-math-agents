import OMAReductions.R_Erdos52_erdos_52_R3_H1_R1_H2_R1_H2_R1

open Finset
open scoped Pointwise

private lemma sumset_card_lower_nat (A : Finset ℕ) (hA : A.Nonempty) :
    2 * A.card - 1 ≤ (A + A).card := by
  let a0 := A.min' hA
  let a1 := A.max' hA
  have ha0 : a0 ∈ A := A.min'_mem hA
  have ha1 : a1 ∈ A := A.max'_mem hA
  let S1 : Finset ℕ := A.image (fun x => a0 + x)
  let S2 : Finset ℕ := (A.erase a0).image (fun x => x + a1)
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

theorem OMA.solution : OMA.R_Erdos52_erdos_52_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro hdyad m hm
  let j := m
  set k := 2 ^ (j + 2)
  have hmk : m ≤ k := by
    have h1 : m < 2 ^ m := Nat.lt_two_pow_self
    have h2 : 2 ^ m ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hk_pos : 0 < k := by positivity
  obtain ⟨D, hD1, hD⟩ := hdyad j
  refine ⟨D, hD1, fun A hpos hgcd hsum hEn => ?_⟩
  by_cases hA0 : A.card = 0
  · rw [hA0, zero_pow (by omega)]
    exact Nat.zero_le _
  by_cases hA1 : A.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1
    have hmul : ({a} * {a} : Finset ℕ).card = 1 := by simp
    rw [Finset.card_singleton, one_pow, hmul, mul_one]
    exact one_le_pow₀ hD1
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hcd : 2 * A.card - 1 ≤ (A + A).card := sumset_card_lower_nat A hne
  have hA_ne2 : A.card ≠ 2 := by
    intro h2
    rw [h2] at hcd hsum
    have h3 : 3 ≤ (A + A).card := by omega
    nlinarith
  have hA3 : 3 ≤ A.card := by omega
  have hbound := hD A hA3 hpos hgcd hcd hsum hEn
  have hexp : (2 * m - 1) * k ≤ (2 * k - 1) * m := by
    have h1 : 1 ≤ 2 * m := by omega
    have h2 : 1 ≤ 2 * k := by omega
    zify [h1, h2]
    nlinarith
  have hpow : (A.card ^ (2 * m - 1)) ^ k ≤ ((D * (A * A).card) ^ m) ^ k := by
    calc (A.card ^ (2 * m - 1)) ^ k
        = A.card ^ ((2 * m - 1) * k) := (pow_mul _ _ _).symm
      _ ≤ A.card ^ ((2 * k - 1) * m) := Nat.pow_le_pow_right (by omega) hexp
      _ = (A.card ^ (2 * k - 1)) ^ m := pow_mul _ _ _
      _ ≤ ((D * (A * A).card) ^ k) ^ m := Nat.pow_le_pow_left hbound m
      _ = ((D * (A * A).card) ^ m) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm k m]
  exact le_of_pow_le_pow_left₀ hk_pos.ne' (Nat.zero_le _) hpow

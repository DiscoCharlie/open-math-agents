import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H3_R1

/-!
Proof of `Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H3.R1.H1`.

1. **Four-set incidence double counting**: each `e ∈ H` has `e.card = 3`, so the number of
   `4`-subsets `S ⊇ e` in `Fin n` is `n - 3` (via bijection `v ↦ insert v e` from `univ \ e`),
   giving `∑ S ∈ univ.powersetCard 4, (H.hypergraphInduce S).card = (n - 3) * H.card`.
2. **Deficit bound**: since `¬ H.ContainsCompleteHypergraph 3 4`, every `4`-set `S` has
   `(H.hypergraphInduce S).card ≤ 3`, so
   `(H.hypergraphInduce S).card + (if (H.hypergraphInduce S).card = 1 then 2 else 0) ≤ 3`.
   Summing over all `n.choose 4` subsets `S` yields `(n - 3) * H.card + 2 * N₁ ≤ 3 * n.choose 4`.
3. **`3 / 4 - δ / 2` density bound**: for `n ≥ 4`, `(n - 3) * n.choose 3 = 4 * n.choose 4`;
   substituting `δ * n.choose 4 ≤ N₁` into the real-cast deficit inequality and dividing by
   `n - 3 > 0` gives `(H.card : ℝ) ≤ (3 / 4 - δ / 2) * (n.choose 3 : ℝ)`.
-/

namespace OMA.P_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H3_R1_H1

open Finset

private lemma induce_card_le_three {n : ℕ} (H : Finset (Finset (Fin n)))
    (hsub : H ⊆ Finset.univ.powersetCard 3)
    (hfree : ¬ H.ContainsCompleteHypergraph 3 4)
    {S : Finset (Fin n)} (hS : S.card = 4) :
    (H.hypergraphInduce S).card ≤ 3 := by
  have hle : H.hypergraphInduce S ⊆ S.powersetCard 3 := by
    intro e he
    rw [Finset.hypergraphInduce, mem_filter] at he
    have he3 : e.card = 3 := (mem_powersetCard.mp (hsub he.1)).2
    exact mem_powersetCard.mpr ⟨he.2, he3⟩
  have hcard4 : (S.powersetCard 3).card = 4 := by
    rw [Finset.card_powersetCard, hS]; decide
  have hbound : (H.hypergraphInduce S).card ≤ 4 :=
    (Finset.card_le_card hle).trans hcard4.le
  by_contra hgt
  have heq4 : (H.hypergraphInduce S).card = 4 := by omega
  have heq_set : H.hypergraphInduce S = S.powersetCard 3 :=
    Finset.eq_of_subset_of_card_le hle (by rw [heq4, hcard4])
  apply hfree
  refine ⟨S, hS, ?_⟩
  rw [← heq_set]
  exact Finset.filter_subset _ H

private lemma sum_induce_eq {n : ℕ} (H : Finset (Finset (Fin n)))
    (hsub : H ⊆ Finset.univ.powersetCard 3) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 4, (H.hypergraphInduce S).card =
      (n - 3) * H.card := by
  have h1 : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 4,
      (H.hypergraphInduce S).card = ∑ e ∈ H, if e ⊆ S then 1 else 0 := by
    intro S _
    rw [Finset.hypergraphInduce, Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ e ∈ H,
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 4, if e ⊆ S then 1 else 0) = n - 3 := by
    intro e he
    have he3 : e.card = 3 := (mem_powersetCard.mp (hsub he)).2
    rw [← Finset.card_filter]
    have hbij :
        (((Finset.univ : Finset (Fin n)).powersetCard 4).filter (fun S => e ⊆ S)).card =
          ((Finset.univ : Finset (Fin n)) \ e).card := by
      refine Finset.card_bij (fun S hS => (S \ e).min' (by
        simp only [mem_filter, mem_powersetCard] at hS
        have hd : (S \ e).card = 1 := by
          rw [Finset.card_sdiff_of_subset hS.2, hS.1.2, he3]
        exact Finset.card_pos.mp (by omega))) ?_ ?_ ?_
      · intro S hS
        simp only [mem_filter, mem_powersetCard] at hS
        have hd : (S \ e).card = 1 := by
          rw [Finset.card_sdiff_of_subset hS.2, hS.1.2, he3]
        have hne : (S \ e).Nonempty := Finset.card_pos.mp (by omega)
        have hm := Finset.min'_mem (S \ e) hne
        exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hm).2⟩
      · intro S₁ hS₁ S₂ hS₂ hEq
        simp only [mem_filter, mem_powersetCard] at hS₁ hS₂
        have hd1 : (S₁ \ e).card = 1 := by
          rw [Finset.card_sdiff_of_subset hS₁.2, hS₁.1.2, he3]
        have hd2 : (S₂ \ e).card = 1 := by
          rw [Finset.card_sdiff_of_subset hS₂.2, hS₂.1.2, he3]
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hd1
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hd2
        have hne1 : (S₁ \ e).Nonempty := Finset.card_pos.mp (by omega)
        have hne2 : (S₂ \ e).Nonempty := Finset.card_pos.mp (by omega)
        have hma : (S₁ \ e).min' hne1 = a := by
          have := Finset.min'_mem (S₁ \ e) hne1
          simpa [ha] using this
        have hmb : (S₂ \ e).min' hne2 = b := by
          have := Finset.min'_mem (S₂ \ e) hne2
          simpa [hb] using this
        have hab : a = b := hma.symm.trans (hEq.trans hmb)
        have hu1 := Finset.sdiff_union_of_subset hS₁.2
        have hu2 := Finset.sdiff_union_of_subset hS₂.2
        rw [ha] at hu1; rw [hb, ← hab] at hu2
        exact hu1.symm.trans hu2
      · intro x hx
        have hxe : x ∉ e := (mem_sdiff.mp hx).2
        refine ⟨insert x e, ?_, ?_⟩
        · simp only [mem_filter, mem_powersetCard]
          exact ⟨⟨subset_univ _, by rw [card_insert_of_notMem hxe, he3]⟩, subset_insert x e⟩
        · have hsdiff : insert x e \ e = {x} := by
            ext y
            simp only [mem_sdiff, mem_insert, mem_singleton]
            constructor
            · rintro ⟨rfl | hye, hnye⟩
              · rfl
              · exact absurd hye hnye
            · rintro rfl
              exact ⟨Or.inl rfl, hxe⟩
          have hne : (insert x e \ e).Nonempty := ⟨x, by rw [hsdiff]; exact mem_singleton_self x⟩
          have hm := Finset.min'_mem (insert x e \ e) hne
          simpa [hsdiff] using hm
    rw [hbij, Finset.card_sdiff_of_subset (subset_univ e), Finset.card_univ, Fintype.card_fin, he3]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma deficit_ineq (n : ℕ) (H : Finset (Finset (Fin n)))
    (hsub : H ⊆ Finset.univ.powersetCard 3)
    (hfree : ¬ H.ContainsCompleteHypergraph 3 4) :
    (n - 3) * H.card +
      2 * (((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 1)).card ≤
      3 * n.choose 4 := by
  have hstep : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 4,
      (H.hypergraphInduce S).card + (if (H.hypergraphInduce S).card = 1 then 2 else 0) ≤ 3 := by
    intro S hS
    have hle := induce_card_le_three H hsub hfree (mem_powersetCard.mp hS).2
    split_ifs <;> omega
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, sum_induce_eq H hsub, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm (n.choose 4) 3] at hsum
  have hN1 :
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 4,
        if (H.hypergraphInduce S).card = 1 then 2 else 0) =
      2 * (((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 1)).card := by
    rw [Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> simp
  rw [hN1] at hsum
  exact hsum

private lemma choose_four_identity (n : ℕ) (_hn : 4 ≤ n) :
    4 * n.choose 4 = (n - 3) * n.choose 3 := by
  have h1 := Nat.choose_succ_right_eq n 3
  linarith

private lemma density_ceiling (n : ℕ) (δ : ℝ) (H : Finset (Finset (Fin n)))
    (hn : 4 ≤ n) (hsub : H ⊆ Finset.univ.powersetCard 3)
    (hfree : ¬ H.ContainsCompleteHypergraph 3 4)
    (hN1 : δ * (n.choose 4 : ℝ) ≤ ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
      (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ)) :
    (H.card : ℝ) ≤ (3 / 4 - δ / 2) * (n.choose 3 : ℝ) := by
  have hdef_nat := deficit_ineq n H hsub hfree
  have hdef : ((n - 3 : ℕ) : ℝ) * (H.card : ℝ) +
      2 * ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) ≤
      3 * (n.choose 4 : ℝ) := by exact_mod_cast hdef_nat
  have hid : (4 : ℝ) * (n.choose 4 : ℝ) = ((n - 3 : ℕ) : ℝ) * (n.choose 3 : ℝ) := by
    exact_mod_cast choose_four_identity n hn
  have hpos : (0 : ℝ) < ((n - 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 3 by omega)
  have hmul : ((n - 3 : ℕ) : ℝ) * (H.card : ℝ) ≤
      ((n - 3 : ℕ) : ℝ) * ((3 / 4 - δ / 2) * (n.choose 3 : ℝ)) := by
    have h1 : ((n - 3 : ℕ) : ℝ) * (H.card : ℝ) ≤ (3 - 2 * δ) * (n.choose 4 : ℝ) := by linarith
    have h2 : (3 - 2 * δ) * (n.choose 4 : ℝ) =
        ((n - 3 : ℕ) : ℝ) * ((3 / 4 - δ / 2) * (n.choose 3 : ℝ)) := by
      calc (3 - 2 * δ) * (n.choose 4 : ℝ)
          = (3 / 4 - δ / 2) * (4 * (n.choose 4 : ℝ)) := by ring
        _ = (3 / 4 - δ / 2) * (((n - 3 : ℕ) : ℝ) * (n.choose 3 : ℝ)) := by rw [hid]
        _ = ((n - 3 : ℕ) : ℝ) * ((3 / 4 - δ / 2) * (n.choose 3 : ℝ)) := by ring
    linarith
  exact le_of_mul_le_mul_left hmul hpos

end OMA.P_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H3_R1.H1 :=
  ⟨OMA.P_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H3_R1_H1.deficit_ineq,
   OMA.P_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H3_R1_H1.density_ceiling⟩

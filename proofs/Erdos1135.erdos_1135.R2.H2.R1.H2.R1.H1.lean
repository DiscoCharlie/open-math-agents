import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R1_H2_R1

open Finset Function

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H2_R1_H2_R1.H1 := by
  intro n k hn h4 h3
  dsimp only
  intro hs hlt
  refine ⟨by omega, by omega, ?_, ?_⟩
  · by_contra hk
    have hk_le : k ≤ 316 := by omega
    have hpow2 : 2 ^ k ≤ 2 ^ 316 := Nat.pow_le_pow_right (by omega) hk_le
    have hpow3 : 3 ^ 200 ≤ 3 ^ ((range k).filter fun i =>
        (fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)^[i] n % 2 = 1).card :=
      Nat.pow_le_pow_right (by omega) hs
    have hhalf : 2 ^ 158 < 3 ^ 100 := by norm_num
    have hcmp : 2 ^ 316 < 3 ^ 200 := by
      have hsq : (2 ^ 158) ^ 2 < (3 ^ 100) ^ 2 := Nat.pow_lt_pow_left hhalf (by omega)
      simpa only [← pow_mul] using hsq
    have hbad : 3 ^ 200 < 3 ^ 200 :=
      lt_of_lt_of_le (lt_of_le_of_lt hpow3 hlt) (le_trans hpow2 hcmp.le)
    exact lt_irrefl _ hbad
  · let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
    let A := (range k).filter fun i => T^[i] n % 2 = 1
    let B := (range k).filter fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      have h1 := (Finset.mem_filter.mp hiA).2
      have h2 := (Finset.mem_filter.mp hiB).2.1
      omega
    have hsub : A ∪ B ⊆ range k :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range] at hcard
    exact hcard

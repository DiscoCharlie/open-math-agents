import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H3_R3_H3_R1_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3_H3_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3_H3_R1_H1_R1.H1]
  intro S hSc h33 B hB hcov
  have hle32 : ∀ i : Fin 4, (B i).card ≤ 32 := by
    intro i
    by_contra hgt
    have hge33 : 33 ≤ (B i).card := by omega
    obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq hge33
    obtain ⟨V, hVsub, hVcard, hVpoly⟩ := h33 W (hWsub.trans (hB i).1) hWcard
    exact (hB i).2 ⟨V, hVsub.trans hWsub, hVcard, hVpoly⟩
  have hswap : (∑ i : Fin 4, (B i).card) = ∑ x ∈ S, (univ.filter fun i : Fin 4 => x ∈ B i).card := by
    have h1 : ∀ i : Fin 4, (B i).card = ∑ x ∈ S, if x ∈ B i then 1 else 0 := by
      intro i
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hB i).1]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  have hsum_le : ∑ i : Fin 4, (B i).card ≤ 128 := by
    calc ∑ i : Fin 4, (B i).card ≤ ∑ _i : Fin 4, 32 := Finset.sum_le_sum fun i _ => hle32 i
      _ = 128 := by decide
  have hsum_ge : 128 ≤ ∑ x ∈ S, (univ.filter fun i : Fin 4 => x ∈ B i).card := by
    calc 128 = 2 * S.card := by omega
      _ = ∑ _x ∈ S, 2 := by simp [mul_comm]
      _ ≤ ∑ x ∈ S, (univ.filter fun i : Fin 4 => x ∈ B i).card := Finset.sum_le_sum hcov
  have hsum_eq : ∑ i : Fin 4, (B i).card = 128 := by omega
  constructor
  · intro i
    have hother : ∑ j ∈ (univ : Finset (Fin 4)).erase i, (B j).card ≤ 96 := by
      calc ∑ j ∈ (univ : Finset (Fin 4)).erase i, (B j).card
          ≤ ∑ _j ∈ (univ : Finset (Fin 4)).erase i, 32 :=
            Finset.sum_le_sum fun j _ => hle32 j
        _ = ((univ : Finset (Fin 4)).erase i).card * 32 := by simp
        _ = 96 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hsplit : (B i).card + ∑ j ∈ (univ : Finset (Fin 4)).erase i, (B j).card =
        ∑ j : Fin 4, (B j).card := Finset.add_sum_erase univ (fun j => (B j).card) (Finset.mem_univ i)
    have := hle32 i
    omega
  · intro x hx
    have hother : 2 * (S.erase x).card ≤
        ∑ y ∈ S.erase x, (univ.filter fun i : Fin 4 => y ∈ B i).card := by
      calc 2 * (S.erase x).card = ∑ _y ∈ S.erase x, 2 := by simp [mul_comm]
        _ ≤ ∑ y ∈ S.erase x, (univ.filter fun i : Fin 4 => y ∈ B i).card :=
          Finset.sum_le_sum fun y hy => hcov y (Finset.mem_of_mem_erase hy)
    have hcard_er : (S.erase x).card = 63 := by rw [Finset.card_erase_of_mem hx, hSc]
    have hsplit : (univ.filter fun i : Fin 4 => x ∈ B i).card +
        ∑ y ∈ S.erase x, (univ.filter fun i : Fin 4 => y ∈ B i).card =
        ∑ y ∈ S, (univ.filter fun i : Fin 4 => y ∈ B i).card :=
      Finset.add_sum_erase S (fun y => (univ.filter fun i : Fin 4 => y ∈ B i).card) hx
    have hge2 := hcov x hx
    omega

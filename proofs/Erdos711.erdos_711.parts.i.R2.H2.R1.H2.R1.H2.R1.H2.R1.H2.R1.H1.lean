import OMAReductions.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

theorem OMA.solution :
    OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n q c V f hV hf hfib hpair
  have hquot : ∀ d ∈ V, 1 ≤ d / f d ∧ d / f d ≤ Nat.sqrt n := by
    intro d hd
    set p := f d
    rcases hf d hd with ⟨hp, hpsq, k, hk⟩
    have hdk : d / p = k := by rw [hk, Nat.mul_div_cancel_left k hp.pos]
    rw [hdk]
    have h1 : 1 ≤ p * k := by rw [← hk]; exact (hV d hd).1
    have h2 : p * k ≤ n := by rw [← hk]; exact (hV d hd).2
    have hk1 : 1 ≤ k := by cases k with | zero => simp at h1 | succ m => exact Nat.succ_pos m
    have hk_le : k ≤ Nat.sqrt n := by
      by_contra hgt
      have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
      have hmul : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ p * k :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    exact ⟨hk1, hk_le⟩
  have hpig : V.card ≤ (V.image f).card * (c * (4 * c + 1)) := by
    calc V.card = ∑ p ∈ V.image f, (V.filter (fun d => f d = p)).card := by
            rw [Finset.card_eq_sum_card_fiberwise (fun d hd => Finset.mem_image_of_mem f hd)]
      _ ≤ ∑ _p ∈ V.image f, c * (4 * c + 1) := Finset.sum_le_sum hfib
      _ = (V.image f).card * (c * (4 * c + 1)) := by simp
  have h2im : 2 ≤ (V.image f).card := by
    by_contra hlt
    have hle1 : (V.image f).card ≤ 1 := by omega
    have hsub0 : (V.image f).card - 1 = 0 := by omega
    rw [hsub0, mul_zero] at hpair
    omega
  exact ⟨hquot, hpig, h2im⟩

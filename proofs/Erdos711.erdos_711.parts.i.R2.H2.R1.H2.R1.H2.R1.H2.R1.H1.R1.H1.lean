import OMAReductions.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset

theorem OMA.solution :
    OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n p V hp hpsq hV
  have hquot : ∀ d ∈ V, p ∣ d → 1 ≤ d / p ∧ d / p ≤ Nat.sqrt n := by
    intro d hd hpd
    rcases hpd with ⟨k, rfl⟩
    have hdk : p * k / p = k := Nat.mul_div_cancel_left k hp.pos
    rw [hdk]
    have h1 : 1 ≤ p * k := (hV (p * k) hd).1
    have h2 : p * k ≤ n := (hV (p * k) hd).2
    have hk1 : 1 ≤ k := by
      cases k with
      | zero => simp at h1
      | succ m => exact Nat.succ_pos m
    have hk_le : k ≤ Nat.sqrt n := by
      by_contra hgt
      have hge : Nat.sqrt n + 1 ≤ k := by omega
      have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
      have hmul : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ p * k :=
        Nat.mul_le_mul (by omega) hge
      omega
    exact ⟨hk1, hk_le⟩
  refine ⟨hquot, ?_⟩
  let S := V.filter (fun d => p ∣ d)
  have hinj : Set.InjOn (fun d : ℕ => d / p) (S : Set ℕ) := by
    intro a ha b hb heq
    have hap : p ∣ a := (Finset.mem_filter.mp ha).2
    have hbp : p ∣ b := (Finset.mem_filter.mp hb).2
    calc a = p * (a / p) := (Nat.mul_div_cancel' hap).symm
      _ = p * (b / p) := congrArg (p * ·) heq
      _ = b := Nat.mul_div_cancel' hbp
  have hsub : S.image (fun d => d / p) ⊆ Icc 1 (Nat.sqrt n) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨d, hd, rfl⟩
    have hd' := Finset.mem_filter.mp hd
    rw [Finset.mem_Icc]
    exact hquot d hd'.1 hd'.2
  calc S.card = (S.image (fun d => d / p)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Icc 1 (Nat.sqrt n)).card := Finset.card_le_card hsub
    _ = Nat.sqrt n := by simp

import OMAReductions.R_Erdos241_erdos_241_R1_H2_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos241_erdos_241_R1_H2_R1_H2_R1.H1 := by
  intro N A hA hB3 hspread
  have hne : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hspread ⟨0, by rw [hemp]; exact Finset.empty_subset _⟩
  have hgap : ∃ x ∈ A, ∃ y ∈ A, N / 32 < y - x := by
    let m := A.min' hne
    have hm : m ∈ A := Finset.min'_mem A hne
    by_contra hno
    push_neg at hno
    apply hspread
    refine ⟨m, fun y hy => ?_⟩
    have hmy : m ≤ y := Finset.min'_le A y hy
    have hle := hno m hm y hy
    rw [Finset.mem_Icc]
    omega
  have hcard2 : 2 ≤ A.card := by
    rcases hgap with ⟨x, hx, y, hy, hgt⟩
    have hne_xy : x ≠ y := by omega
    have hsub : ({x, y} : Finset ℕ) ⊆ A := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    calc 2 = ({x, y} : Finset ℕ).card := (Finset.card_pair hne_xy).symm
      _ ≤ A.card := Finset.card_le_card hsub
  have hsum_val : ∀ s : Finset ℕ, s.sum id = s.val.sum := fun s => by
    induction s using Finset.induction with
    | empty => rfl
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha, id_eq, Finset.insert_val_of_notMem ha, Multiset.sum_cons]
      exact congrArg (a + ·) ih
  have hch : Nat.choose A.card 3 ≤ 3 * N := by
    let S3 := A.powersetCard 3
    have hcardS3 : S3.card = Nat.choose A.card 3 := Finset.card_powersetCard 3 A
    have hinj : Set.InjOn (fun s : Finset ℕ => s.sum id) (S3 : Set (Finset ℕ)) := by
      intro s hs t ht heq
      simp only [S3, Finset.mem_coe, Finset.mem_powersetCard] at hs ht
      have hms : s.val = t.val := by
        apply hB3 s.val t.val hs.2 ht.2
        · intro x hx; exact hs.1 hx
        · intro x hx; exact ht.1 hx
        · rw [← hsum_val s, ← hsum_val t]; exact heq
      exact Finset.val_injective hms
    have hmaps : S3.image (fun s : Finset ℕ => s.sum id) ⊆ Icc 1 (3 * N) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨s, hs, rfl⟩
      simp only [S3, Finset.mem_powersetCard] at hs
      have hsum_ge : 3 ≤ s.sum id := by
        calc 3 = ∑ _x ∈ s, 1 := by simp [hs.2]
          _ ≤ ∑ x ∈ s, x := Finset.sum_le_sum fun x hx => (Finset.mem_Icc.mp (hA (hs.1 hx))).1
      have hsum_le : s.sum id ≤ 3 * N := by
        calc ∑ x ∈ s, x ≤ ∑ _x ∈ s, N :=
              Finset.sum_le_sum fun x hx => (Finset.mem_Icc.mp (hA (hs.1 hx))).2
          _ = 3 * N := by simp [hs.2]
      rw [Finset.mem_Icc]; omega
    calc Nat.choose A.card 3 = S3.card := hcardS3.symm
      _ = (S3.image (fun s : Finset ℕ => s.sum id)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Icc 1 (3 * N)).card := Finset.card_le_card hmaps
      _ = 3 * N := by simp
  exact ⟨hcard2, hgap, hch⟩

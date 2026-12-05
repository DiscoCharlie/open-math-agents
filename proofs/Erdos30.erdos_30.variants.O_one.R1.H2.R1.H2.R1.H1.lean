import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R1_H2_R1_H2_R1

private lemma nat_cs {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, (f x) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    rcases eq_or_ne s.card 0 with h0 | hpos
    · rw [Finset.card_eq_zero.mp h0]; simp
    · zify at ih ⊢
      set n : ℤ := (s.card : ℤ)
      set S : ℤ := ∑ x ∈ s, (f x : ℤ)
      set Q : ℤ := ∑ x ∈ s, (f x : ℤ) ^ 2
      set v : ℤ := (f a : ℤ)
      have hn : 0 < n := by dsimp [n]; omega
      have hprod : 0 ≤ n * ((n + 1) * (v ^ 2 + Q) - (v + S) ^ 2) := by
        have h1 : 0 ≤ (n * v - S) ^ 2 := sq_nonneg (n * v - S)
        have h2 : 0 ≤ (n + 1) * (n * Q - S ^ 2) :=
          mul_nonneg (by omega) (sub_nonneg.mpr ih)
        have hid : n * ((n + 1) * (v ^ 2 + Q) - (v + S) ^ 2) =
            (n * v - S) ^ 2 + (n + 1) * (n * Q - S ^ 2) := by ring
        linarith
      by_contra hlt
      push_neg at hlt
      have hneg : n * ((n + 1) * (v ^ 2 + Q) - (v + S) ^ 2) < 0 :=
        mul_neg_of_pos_of_neg hn (by linarith)
      linarith

private lemma two_mul_sum_range (w : ℕ) :
    2 * ∑ k ∈ Finset.range w, k = w * (w - 1) := by
  induction w with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rcases n with _ | n
    · simp
    · simp [Nat.mul_add, Nat.add_mul]; ring

private lemma erdos_turan_window (L w : ℕ) (hw : 1 ≤ w) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 L) (hSid : IsSidon (A : Set ℕ)) :
    w * A.card ^ 2 ≤ (L + w) * (w + A.card) := by
  let J : Finset ℕ := Finset.Icc 1 (L + w)
  let win (x j : ℕ) : Prop := j < x + w ∧ x ≤ j
  let cnt (j : ℕ) : ℕ := (A.filter (fun x ↦ win x j)).card
  have hJ_card : J.card = L + w := by simp [J]
  have hsum1 : ∑ j ∈ J, cnt j = w * A.card := by
    calc ∑ j ∈ J, cnt j
        = ∑ j ∈ J, ∑ x ∈ A, (if win x j then 1 else 0) :=
            Finset.sum_congr rfl fun j _ ↦ by dsimp only [cnt]; rw [Finset.card_filter]
      _ = ∑ x ∈ A, ∑ j ∈ J, (if win x j then 1 else 0) := Finset.sum_comm
      _ = ∑ x ∈ A, w := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hxI := Finset.mem_Icc.mp (hA hx)
            rw [← Finset.card_filter]
            have hfilt : J.filter (fun j ↦ win x j) = Finset.Ico x (x + w) := by
              ext j; simp only [J, win, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
            rw [hfilt, Nat.card_Ico]; omega
      _ = w * A.card := by simp [mul_comm]
  have hpair_card (p : ℕ × ℕ) (hp : p ∈ A ×ˢ A) :
      (J.filter (fun j ↦ win p.1 j ∧ win p.2 j)).card ≤
        (if p.1 = p.2 then w else 0) +
        (if p.1 < p.2 ∧ p.2 - p.1 < w then w - (p.2 - p.1) else 0) +
        (if p.2 < p.1 ∧ p.1 - p.2 < w then w - (p.1 - p.2) else 0) := by
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · by_cases hdiff : p.2 - p.1 < w
      · have hsub : J.filter (fun j ↦ win p.1 j ∧ win p.2 j) ⊆ Finset.Ico p.2 (p.1 + w) := by
          intro j hj; simp only [Finset.mem_filter, win, Finset.mem_Ico] at hj ⊢; omega
        have hle := Finset.card_le_card hsub
        rw [Nat.card_Ico] at hle
        simp only [ne_of_lt hlt, ↓reduceIte, hlt, hdiff, and_self, not_lt_of_gt hlt,
          false_and, zero_add, add_zero]
        omega
      · have hemp : J.filter (fun j ↦ win p.1 j ∧ win p.2 j) = ∅ := by
          ext j; simp only [Finset.mem_filter, win, Finset.notMem_empty, iff_false]; omega
        rw [hemp]; simp
    · have hsub : J.filter (fun j ↦ win p.1 j ∧ win p.2 j) ⊆ Finset.Ico p.1 (p.1 + w) := by
        intro j hj; simp only [Finset.mem_filter, win, Finset.mem_Ico] at hj ⊢; omega
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hle
      simp only [heq, ↓reduceIte, lt_self_iff_false, false_and, add_zero] at hle ⊢
      omega
    · by_cases hdiff : p.1 - p.2 < w
      · have hsub : J.filter (fun j ↦ win p.1 j ∧ win p.2 j) ⊆ Finset.Ico p.1 (p.2 + w) := by
          intro j hj; simp only [Finset.mem_filter, win, Finset.mem_Ico] at hj ⊢; omega
        have hle := Finset.card_le_card hsub
        rw [Nat.card_Ico] at hle
        simp only [ne_of_gt hgt, ↓reduceIte, not_lt_of_gt hgt, false_and, hgt, hdiff,
          and_self, zero_add]
        omega
      · have hemp : J.filter (fun j ↦ win p.1 j ∧ win p.2 j) = ∅ := by
          ext j; simp only [Finset.mem_filter, win, Finset.notMem_empty, iff_false]; omega
        rw [hemp]; simp
  have hsum2_eq : ∑ j ∈ J, (cnt j) ^ 2 =
      ∑ p ∈ A ×ˢ A, (J.filter (fun j ↦ win p.1 j ∧ win p.2 j)).card := by
    calc ∑ j ∈ J, (cnt j) ^ 2
        = ∑ j ∈ J, (A.filter (fun x ↦ win x j)).card * (A.filter (fun y ↦ win y j)).card := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [cnt]; rw [sq]
      _ = ∑ j ∈ J, ((A ×ˢ A).filter (fun p ↦ win p.1 j ∧ win p.2 j)).card := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.card_product]
            congr 1; ext ⟨x, y⟩; simp only [Finset.mem_product, Finset.mem_filter]; tauto
      _ = ∑ j ∈ J, ∑ p ∈ A ×ˢ A, (if win p.1 j ∧ win p.2 j then 1 else 0) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [Finset.card_filter]
      _ = ∑ p ∈ A ×ˢ A, ∑ j ∈ J, (if win p.1 j ∧ win p.2 j then 1 else 0) := Finset.sum_comm
      _ = ∑ p ∈ A ×ˢ A, (J.filter (fun j ↦ win p.1 j ∧ win p.2 j)).card :=
            Finset.sum_congr rfl fun p _ ↦ by rw [Finset.card_filter]
  have hdiag : ∑ p ∈ A ×ˢ A, (if p.1 = p.2 then w else 0) = w * A.card := by
    rw [Finset.sum_product]
    trans ∑ x ∈ A, w
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.sum_ite_eq A x (fun _ ↦ w), if_pos hx]
    · simp [mul_comm]
  have hlt_bound : ∑ p ∈ A ×ˢ A, (if p.1 < p.2 ∧ p.2 - p.1 < w then w - (p.2 - p.1) else 0) ≤
      ∑ d ∈ Finset.range w, d := by
    let P_lt := (A ×ˢ A).filter (fun p ↦ p.1 < p.2 ∧ p.2 - p.1 < w)
    rw [← Finset.sum_filter]
    have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ w - (p.2 - p.1)) (P_lt : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      dsimp only at heq
      simp only [P_lt, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
      have hdiff_eq : p.2 - p.1 = q.2 - q.1 := by omega
      have hsum : p.2 + q.1 = q.2 + p.1 := by omega
      have hS := hSid p.2 hp.1.2 q.2 hq.1.2 q.1 hq.1.1 p.1 hp.1.1 hsum
      rcases hS with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext h2.symm h1
      · omega
    have hmaps : Set.MapsTo (fun p : ℕ × ℕ ↦ w - (p.2 - p.1)) (P_lt : Set (ℕ × ℕ))
        (Finset.range w : Set ℕ) := by
      intro p hp
      simp only [P_lt, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hp ⊢
      omega
    calc ∑ p ∈ P_lt, (w - (p.2 - p.1))
        = ∑ d ∈ P_lt.image (fun p : ℕ × ℕ ↦ w - (p.2 - p.1)), d :=
            (Finset.sum_image (f := id) hinj).symm
      _ ≤ ∑ d ∈ Finset.range w, d :=
            Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun p hp ↦ hmaps hp)
  have hgt_bound : ∑ p ∈ A ×ˢ A, (if p.2 < p.1 ∧ p.1 - p.2 < w then w - (p.1 - p.2) else 0) ≤
      ∑ d ∈ Finset.range w, d := by
    let P_gt := (A ×ˢ A).filter (fun p ↦ p.2 < p.1 ∧ p.1 - p.2 < w)
    rw [← Finset.sum_filter]
    have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ w - (p.1 - p.2)) (P_gt : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      dsimp only at heq
      simp only [P_gt, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
      have hdiff_eq : p.1 - p.2 = q.1 - q.2 := by omega
      have hsum : p.1 + q.2 = q.1 + p.2 := by omega
      have hS := hSid p.1 hp.1.1 q.1 hq.1.1 q.2 hq.1.2 p.2 hp.1.2 hsum
      rcases hS with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext h1 h2.symm
      · omega
    have hmaps : Set.MapsTo (fun p : ℕ × ℕ ↦ w - (p.1 - p.2)) (P_gt : Set (ℕ × ℕ))
        (Finset.range w : Set ℕ) := by
      intro p hp
      simp only [P_gt, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hp ⊢
      omega
    calc ∑ p ∈ P_gt, (w - (p.1 - p.2))
        = ∑ d ∈ P_gt.image (fun p : ℕ × ℕ ↦ w - (p.1 - p.2)), d :=
            (Finset.sum_image (f := id) hinj).symm
      _ ≤ ∑ d ∈ Finset.range w, d :=
            Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun p hp ↦ hmaps hp)
  have hsum2_le : ∑ j ∈ J, (cnt j) ^ 2 ≤ w * (w + A.card) := by
    rw [hsum2_eq]
    calc ∑ p ∈ A ×ˢ A, (J.filter (fun j ↦ win p.1 j ∧ win p.2 j)).card
        ≤ ∑ p ∈ A ×ˢ A, ((if p.1 = p.2 then w else 0) +
            (if p.1 < p.2 ∧ p.2 - p.1 < w then w - (p.2 - p.1) else 0) +
            (if p.2 < p.1 ∧ p.1 - p.2 < w then w - (p.1 - p.2) else 0)) :=
            Finset.sum_le_sum hpair_card
      _ = (∑ p ∈ A ×ˢ A, (if p.1 = p.2 then w else 0)) +
          (∑ p ∈ A ×ˢ A, (if p.1 < p.2 ∧ p.2 - p.1 < w then w - (p.2 - p.1) else 0)) +
          (∑ p ∈ A ×ˢ A, (if p.2 < p.1 ∧ p.1 - p.2 < w then w - (p.1 - p.2) else 0)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ w * A.card + ∑ d ∈ Finset.range w, d + ∑ d ∈ Finset.range w, d := by
            rw [hdiag]; omega
      _ = w * A.card + 2 * ∑ d ∈ Finset.range w, d := by ring
      _ = w * A.card + w * (w - 1) := by rw [two_mul_sum_range]
      _ ≤ w * (w + A.card) := by
            have h1 : w * (w - 1) ≤ w * w := Nat.mul_le_mul_left w (Nat.sub_le w 1)
            nlinarith
  have hcs := nat_cs J cnt
  rw [hsum1, hJ_card] at hcs
  have hmul : (w * A.card) ^ 2 ≤ (L + w) * (w * (w + A.card)) :=
    le_trans hcs (Nat.mul_le_mul_left (L + w) hsum2_le)
  have hrew : w * (w * A.card ^ 2) ≤ w * ((L + w) * (w + A.card)) := by
    calc w * (w * A.card ^ 2) = (w * A.card) ^ 2 := by ring
      _ ≤ (L + w) * (w * (w + A.card)) := hmul
      _ = w * ((L + w) * (w + A.card)) := by ring
  exact Nat.le_of_mul_le_mul_left hrew (by omega)

theorem OMA.solution : OMA.R_Erdos30_erdos_30_variants_O_one_R1_H2_R1_H2_R1.H1 := by
  intro M k B hk hM hB hSid hcard
  set s : ℕ := Nat.sqrt (2 * k) + 1
  have hs_pos : 1 ≤ s := Nat.succ_le_succ (Nat.zero_le _)
  have hs_sq : 2 * k < s ^ 2 := by
    dsimp only [s]
    have := Nat.lt_succ_sqrt (2 * k)
    nlinarith
  set w : ℕ := 2 * k * s
  have hw_pos : 1 ≤ w := by dsimp only [w]; nlinarith
  have het := erdos_turan_window M w hw_pos B hB hSid
  rw [hcard] at het
  have hbound : w * (4 * k ^ 2) < w * (M + 4 * k * s + 2 * k) := by
    have h1 : w * (2 * k) ^ 2 = w * (4 * k ^ 2) := by ring
    rw [h1] at het
    have h2 : (M + w) * (w + 2 * k) = w * M + 2 * k * M + w ^ 2 + 2 * k * w := by ring
    rw [h2] at het
    have h3 : 2 * k * M < 8 * k ^ 3 := by nlinarith
    have h4 : 8 * k ^ 3 < 4 * k ^ 2 * s ^ 2 := by
      have : 4 * k ^ 2 * (2 * k) < 4 * k ^ 2 * s ^ 2 :=
        Nat.mul_lt_mul_of_pos_left hs_sq (by nlinarith)
      linarith
    have h5 : w ^ 2 + 2 * k * w + 4 * k ^ 2 * s ^ 2 = w * (4 * k * s + 2 * k) := by
      dsimp only [w]; ring
    linarith
  have hlt := Nat.lt_of_mul_lt_mul_left hbound
  omega

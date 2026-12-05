import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R4_H2_R1

/-!
# Proof of `Erdos30.erdos_30.variants.O_one.R4.H2.R1.H1`

Establishes:
1. Sidon pairwise-difference injectivity `A.card * (A.card - 1) ≤ 2 * (N - 1)` for `A ⊆ Icc 1 N`,
   yielding `m < 9 * s` for `N = (6 * s)^2`, `s ≥ 150`.
2. Mirror-reflection symmetry `x ↦ (6 * s)^2 + 1 - x` swapping the two halves of `[1, (6 * s)^2]`.
-/

private lemma sidon_diff_bound {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    A.card * (A.card - 1) ≤ 2 * (N - 1) := by
  let P := (A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 < p.2)
  let Q := (A ×ˢ A).filter (fun p : ℕ × ℕ => p.2 < p.1)
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [P, Q, Finset.mem_filter] at hp hq
    omega
  have hcard_eq : P.card = Q.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [P, Q, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro q hq
      simp only [P, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨(q.2, q.1), ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
  have hunion : P ∪ Q = A.offDiag := by
    ext p
    simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨h1, h2⟩, hlt⟩ | ⟨⟨h1, h2⟩, hlt⟩)
      · exact ⟨h1, h2, by omega⟩
      · exact ⟨h1, h2, by omega⟩
    · rintro ⟨h1, h2, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨h1, h2⟩, hlt⟩
      · exact Or.inr ⟨⟨h1, h2⟩, hgt⟩
  have h2P : 2 * P.card = A.card * (A.card - 1) := by
    have hc : (P ∪ Q).card = A.offDiag.card := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, ← hcard_eq, Finset.offDiag_card] at hc
    have hmul : A.card * A.card - A.card = A.card * (A.card - 1) := by
      cases hcA : A.card with
      | zero => simp
      | succ n =>
        rw [Nat.add_sub_cancel]
        have hring : (n + 1) * n + (n + 1) = (n + 1) * (n + 1) := by ring
        omega
    omega
  have hPinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (P : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ hdiff
    simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    dsimp only at hdiff
    have hsum : p₁.2 + p₂.1 = p₂.2 + p₁.1 := by omega
    rcases hS p₁.2 hp₁.1.2 p₂.2 hp₂.1.2 p₂.1 hp₂.1.1 p₁.1 hp₁.1.1 hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h2.symm h1
    · omega
  have hPimg : P.image (fun p : ℕ × ℕ => p.2 - p.1) ⊆ Finset.Icc 1 (N - 1) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    have h1 := Finset.mem_Icc.mp (hsub hp.1.1)
    have h2 := Finset.mem_Icc.mp (hsub hp.1.2)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hP_le : P.card ≤ N - 1 := by
    calc
      P.card = (P.image (fun p : ℕ × ℕ => p.2 - p.1)).card :=
        (Finset.card_image_of_injOn hPinj).symm
      _ ≤ (Finset.Icc 1 (N - 1)).card := Finset.card_le_card hPimg
      _ = N - 1 := by simp
  omega

private lemma isSidon_reflect {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    IsSidon ((A.image (fun x => N + 1 - x) : Finset ℕ) : Set ℕ) := by
  intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hsum
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha₁ hb₁ ha₂ hb₂
  rcases ha₁ with ⟨a₁', ha₁', rfl⟩
  rcases hb₁ with ⟨b₁', hb₁', rfl⟩
  rcases ha₂ with ⟨a₂', ha₂', rfl⟩
  rcases hb₂ with ⟨b₂', hb₂', rfl⟩
  have ha₁1 := Finset.mem_Icc.mp (hsub ha₁')
  have hb₁1 := Finset.mem_Icc.mp (hsub hb₁')
  have ha₂1 := Finset.mem_Icc.mp (hsub ha₂')
  have hb₂1 := Finset.mem_Icc.mp (hsub hb₂')
  have hsum' : a₁' + a₂' = b₁' + b₂' := by omega
  rcases hS a₁' ha₁' b₁' hb₁' a₂' ha₂' b₂' hb₂' hsum' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem OMA.solution : OMA.R_Erdos30_erdos_30_variants_O_one_R4_H2_R1.H1 := by
  rintro ⟨k, hk⟩
  refine ⟨k, fun s m hs hm hA_ex => ?_⟩
  rcases hA_ex with ⟨A, hA_sub, hA_sid, hA_card, hL, hR⟩
  have hdiff : m * (m - 1) ≤ 2 * ((6 * s) ^ 2 - 1) := by
    rw [← hA_card]
    exact sidon_diff_bound hA_sub hA_sid
  have hm_lt : m < 9 * s := by
    by_contra hge
    push Not at hge
    have hmul : 9 * s * (9 * s - 1) ≤ m * (m - 1) :=
      Nat.mul_le_mul hge (Nat.sub_le_sub_right hge 1)
    have hsq : 9 * s * (9 * s - 1) + 9 * s = 81 * s ^ 2 := by
      have h1 : 1 ≤ 9 * s := by omega
      have h2 : 9 * s * (9 * s - 1 + 1) = 9 * s * (9 * s - 1) + 9 * s := Nat.mul_succ (9 * s) (9 * s - 1)
      rw [Nat.sub_add_cancel h1] at h2
      nlinarith
    have hle2 : 2 * ((6 * s) ^ 2 - 1) ≤ 2 * (6 * s) ^ 2 := by omega
    have hbound : 2 * (6 * s) ^ 2 + 9 * s < 81 * s ^ 2 := by nlinarith
    omega
  set N : ℕ := (6 * s) ^ 2
  set half : ℕ := N / 2
  have hN_even : 2 * half = N := by
    have : N = 2 * (18 * s ^ 2) := by dsimp [N]; ring
    omega
  by_cases hbal : (A.filter (· ≤ half)).card ≤ (A.filter (half < ·)).card
  · exact hk s m hs hm hm_lt ⟨A, hA_sub, hA_sid, hA_card, hbal, hR⟩
  · push_neg at hbal
    let f : ℕ → ℕ := fun x => N + 1 - x
    let B : Finset ℕ := A.image f
    have hfinj : Set.InjOn f (A : Set ℕ) := by
      intro x hx y hy hxy
      have hx1 := Finset.mem_Icc.mp (hA_sub hx)
      have hy1 := Finset.mem_Icc.mp (hA_sub hy)
      dsimp [f] at hxy
      omega
    have hB_sub : B ⊆ Finset.Icc 1 N := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hx1 := Finset.mem_Icc.mp (hA_sub hx)
      exact Finset.mem_Icc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩
    have hB_sid : IsSidon (B : Set ℕ) := isSidon_reflect hA_sub hA_sid
    have hB_card : B.card = m := by
      rw [Finset.card_image_of_injOn hfinj, hA_card]
    have hBL : (B.filter (· ≤ half)).card = (A.filter (half < ·)).card := by
      refine Finset.card_bij (fun y _ => N + 1 - y) ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_filter] at hy ⊢
        rcases Finset.mem_image.mp hy.1 with ⟨x, hx, rfl⟩
        have hx1 := Finset.mem_Icc.mp (hA_sub hx)
        have hfx : N + 1 - f x = x := by dsimp [f]; omega
        rw [hfx]
        exact ⟨hx, by dsimp [f] at hy; omega⟩
      · intro y₁ hy₁ y₂ hy₂ h
        have h1 := Finset.mem_Icc.mp (hB_sub (Finset.mem_filter.mp hy₁).1)
        have h2 := Finset.mem_Icc.mp (hB_sub (Finset.mem_filter.mp hy₂).1)
        omega
      · intro x hx
        rw [Finset.mem_filter] at hx
        have hx1 := Finset.mem_Icc.mp (hA_sub hx.1)
        refine ⟨f x, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hx.1, by dsimp [f]; omega⟩, ?_⟩
        dsimp [f]; omega
    have hBR : (B.filter (half < ·)).card = (A.filter (· ≤ half)).card := by
      refine Finset.card_bij (fun y _ => N + 1 - y) ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_filter] at hy ⊢
        rcases Finset.mem_image.mp hy.1 with ⟨x, hx, rfl⟩
        have hx1 := Finset.mem_Icc.mp (hA_sub hx)
        have hfx : N + 1 - f x = x := by dsimp [f]; omega
        rw [hfx]
        exact ⟨hx, by dsimp [f] at hy; omega⟩
      · intro y₁ hy₁ y₂ hy₂ h
        have h1 := Finset.mem_Icc.mp (hB_sub (Finset.mem_filter.mp hy₁).1)
        have h2 := Finset.mem_Icc.mp (hB_sub (Finset.mem_filter.mp hy₂).1)
        omega
      · intro x hx
        rw [Finset.mem_filter] at hx
        have hx1 := Finset.mem_Icc.mp (hA_sub hx.1)
        refine ⟨f x, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hx.1, by dsimp [f]; omega⟩, ?_⟩
        dsimp [f]; omega
    have hBL' : (B.filter (· ≤ (6 * s) ^ 2 / 2)).card = (A.filter ((6 * s) ^ 2 / 2 < ·)).card := hBL
    have hBR' : (B.filter ((6 * s) ^ 2 / 2 < ·)).card = (A.filter (· ≤ (6 * s) ^ 2 / 2)).card := hBR
    have hbal' : (A.filter ((6 * s) ^ 2 / 2 < ·)).card < (A.filter (· ≤ (6 * s) ^ 2 / 2)).card := hbal
    exact hk s m hs hm hm_lt ⟨B, hB_sub, hB_sid, hB_card, by rw [hBL', hBR']; exact hbal'.le,
      by rw [hBR']; exact hL⟩

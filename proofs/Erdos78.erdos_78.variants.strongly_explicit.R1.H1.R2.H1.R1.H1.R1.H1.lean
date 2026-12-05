import OMAReductions.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R2_H1_R1_H1_R1

open Finset

theorem OMA.solution :
    OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro f N B h j
  dsimp only
  let S0 := (range B).filter fun x => f (N, x) / 2 ^ h = 2 * j + Bool.toNat false
  let S1 := (range B).filter fun x => f (N, x) / 2 ^ h = 2 * j + Bool.toNat true
  let S := (range B).filter fun x => f (N, x) / 2 ^ (h + 1) = j
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [S0, S1, Finset.mem_filter, Bool.toNat_false, Bool.toNat_true] at hx0 hx1
    omega
  have hunion : S0 ∪ S1 = S := by
    ext x
    simp only [S0, S1, S, Finset.mem_union, Finset.mem_filter, Bool.toNat_false, Bool.toNat_true,
      add_zero]
    constructor
    · rintro (⟨hx, h0⟩ | ⟨hx, h1⟩)
      · refine ⟨hx, ?_⟩
        rw [pow_succ, ← Nat.div_div_eq_div_mul, h0]
        omega
      · refine ⟨hx, ?_⟩
        rw [pow_succ, ← Nat.div_div_eq_div_mul, h1]
        omega
    · rintro ⟨hx, hdiv⟩
      rw [pow_succ, ← Nat.div_div_eq_div_mul] at hdiv
      have hrem : f (N, x) / 2 ^ h % 2 = 0 ∨ f (N, x) / 2 ^ h % 2 = 1 := by omega
      have hdecomp := Nat.div_add_mod (f (N, x) / 2 ^ h) 2
      rcases hrem with h0 | h1
      · left; exact ⟨hx, by omega⟩
      · right; exact ⟨hx, by omega⟩
  have hcard_eq : S0.card + S1.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  refine ⟨hcard_eq, ?_⟩
  rw [hcard_eq]
  calc S.card ≤ (range B).card := Finset.card_filter_le _ _
    _ = B := Finset.card_range B

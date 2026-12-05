import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R1_H1_R1

/-!
# Proof of `Erdos138.erdos_138.variants.upper.R1.H2.R2.H3.R1.H1.R1.H1`

Proves `|f x| ≤ 1` and `∑ x : ZMod P, f x = 0` for the balanced indicator
`f(x) = 1_A(x) - (|A| / N) * 1_{[1, N]}(x)` on `ZMod P` (`A ⊆ Icc 1 N`, `1 ≤ N < P`).
-/

open Finset in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R1_H1_R1.H1 := by
  intro N P _ hN1 hNP A hA
  dsimp only
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hA_le : A.card ≤ N := by
    simpa using Finset.card_le_card hA
  have hδ_nonneg : 0 ≤ (A.card : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
  have hδ_le_one : (A.card : ℝ) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hN_pos]
    exact_mod_cast hA_le
  constructor
  · intro x
    by_cases hxA : x.val ∈ A
    · have hxI : x.val ∈ Icc 1 N := hA hxA
      simp only [hxA, hxI, ite_true, mul_one]
      rw [abs_le]
      constructor <;> linarith
    · by_cases hxI : x.val ∈ Icc 1 N
      · simp only [hxA, hxI, ite_false, ite_true, mul_one, zero_sub, abs_neg]
        rw [abs_of_nonneg hδ_nonneg]
        exact hδ_le_one
      · simp [hxA, hxI]
  · have hcount_sub : ∀ S : Finset ℕ, S ⊆ Icc 1 N →
        (∑ x : ZMod P, if x.val ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
      intro S hS
      rw [Finset.sum_boole]
      congr 1
      refine Finset.card_bij (fun (x : ZMod P) _ => x.val) ?_ ?_ ?_
      · intro x hx
        exact (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ hval
        exact ZMod.val_injective P hval
      · intro m hm
        have hmN : m ≤ N := (Finset.mem_Icc.mp (hS hm)).2
        have hmP : m < P := lt_of_le_of_lt hmN hNP
        refine ⟨(m : ZMod P), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ZMod.val_natCast_of_lt hmP⟩
        rwa [ZMod.val_natCast_of_lt hmP]
    have hsumA : (∑ x : ZMod P, if x.val ∈ A then (1 : ℝ) else 0) = (A.card : ℝ) :=
      hcount_sub A hA
    have hsumI : (∑ x : ZMod P, if x.val ∈ Icc 1 N then (1 : ℝ) else 0) = (N : ℝ) := by
      simpa using hcount_sub (Icc 1 N) subset_rfl
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsumA, hsumI]
    field_simp [hN_pos.ne']
    ring

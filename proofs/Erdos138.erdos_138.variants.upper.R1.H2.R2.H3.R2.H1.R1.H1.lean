import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R2_H1_R1

open Finset
open scoped BigOperators Classical

private lemma card_filter_val_mem (P : ℕ) [NeZero P] (S : Finset ℕ) (hS : ∀ n ∈ S, n < P) :
    (univ.filter (fun x : ZMod P => x.val ∈ S)).card = S.card := by
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx; exact (Finset.mem_filter.mp hx).2
  · intro x₁ _ x₂ _ h
    exact ZMod.val_injective P h
  · intro n hn
    refine ⟨(n : ZMod P), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rwa [ZMod.val_natCast_of_lt (hS n hn)]
    · exact ZMod.val_natCast_of_lt (hS n hn)

theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R2_H1_R1.H1 := by
  intro N P _ A hN hPN hA
  dsimp only
  have hAcard : A.card ≤ N := by
    calc A.card ≤ (Icc 1 N).card := Finset.card_le_card hA
      _ = N := by simp
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hδ0 : 0 ≤ (A.card : ℝ) / N := by positivity
  have hδ1 : (A.card : ℝ) / N ≤ 1 := by
    rw [div_le_one hNpos]; exact_mod_cast hAcard
  refine ⟨?_, ?_⟩
  · intro x
    by_cases hxA : x.val ∈ A
    · have hxI : x.val ∈ Icc 1 N := hA hxA
      simp only [hxA, hxI, ↓reduceIte, mul_one]
      rw [abs_le]; constructor <;> linarith
    · by_cases hxI : x.val ∈ Icc 1 N
      · simp only [hxA, hxI, ↓reduceIte, mul_one, zero_sub, abs_neg]
        rw [abs_of_nonneg hδ0]; exact hδ1
      · simp [hxA, hxI]
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hS1 : ∑ x : ZMod P, (if x.val ∈ A then (1 : ℝ) else 0) = (A.card : ℝ) := by
      rw [Finset.sum_boole]
      have hlt : ∀ n ∈ A, n < P := fun n hn => by
        have := (Finset.mem_Icc.mp (hA hn)).2; omega
      exact_mod_cast card_filter_val_mem P A hlt
    have hS2 : ∑ x : ZMod P, (if x.val ∈ Icc 1 N then (1 : ℝ) else 0) = (N : ℝ) := by
      rw [Finset.sum_boole]
      have hlt : ∀ n ∈ Icc 1 N, n < P := fun n hn => by
        have := (Finset.mem_Icc.mp hn).2; omega
      rw [card_filter_val_mem P (Icc 1 N) hlt]
      simp
    rw [hS1, hS2, div_mul_cancel₀ _ hNpos.ne', sub_self]

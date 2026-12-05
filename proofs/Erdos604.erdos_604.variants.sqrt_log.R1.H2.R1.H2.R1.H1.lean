import OMAReductions.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1_H2_R1

/-!
Proof of `Erdos604.erdos_604.variants.sqrt_log.R1.H2.R1.H2.R1.H1`.

1. **Pin-wise Cauchy–Schwarz**: for each `x ∈ B`, partitioning `B.erase x` by distance to `x`
   gives `(B.card - 1) ^ 2 ≤ d_x * E_x`, where `d_x = ((B.erase x).image (dist · x)).card` and
   `E_x = ((B.erase x ×ˢ B.erase x).filter (fun p => dist p.1 x = dist p.2 x)).card`.
2. **Global Cauchy–Schwarz**: taking real square roots gives `((B.card - 1 : ℕ) : ℝ) ≤ √(d_x) * √(E_x)`.
   Summing over `x ∈ B` and applying `Finset.sum_mul_sq_le_sq_mul_sq` yields
   `((B.card : ℝ) * ((B.card - 1 : ℕ) : ℝ)) ^ 2 ≤ (∑ x ∈ B, (d_x : ℝ)) * (∑ x ∈ B, (E_x : ℝ))`,
   which casts back cleanly to `B.card ^ 2 * (B.card - 1) ^ 2 ≤ S_pin(B) * E_pin(B)` in `ℕ`.
-/

namespace OMA.P_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1_H2_R1_H1

open Finset
open scoped EuclideanGeometry Classical

private lemma card_dist_pairs_eq_sum_sq (B : Finset ℝ²) (x : ℝ²) :
    ((B.erase x ×ˢ B.erase x).filter (fun p => dist p.1 x = dist p.2 x)).card =
      ∑ r ∈ (B.erase x).image (fun y => dist y x),
        ((B.erase x).filter (fun y => dist y x = r)).card ^ 2 := by
  let D := (B.erase x).image (fun y => dist y x)
  have hmaps : ∀ p ∈ (B.erase x ×ˢ B.erase x).filter (fun p => dist p.1 x = dist p.2 x),
      dist p.1 x ∈ D := by
    intro p hp
    simp only [mem_filter, mem_product] at hp
    exact mem_image_of_mem _ hp.1.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun r _ => ?_
  have heq :
      (((B.erase x ×ˢ B.erase x).filter (fun p => dist p.1 x = dist p.2 x)).filter
        (fun p => dist p.1 x = r)) =
      ((B.erase x).filter (fun y => dist y x = r)) ×ˢ
        ((B.erase x).filter (fun y => dist y x = r)) := by
    ext ⟨y, z⟩
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨hy, hz⟩, hyz⟩, hyr⟩
      exact ⟨⟨hy, hyr⟩, ⟨hz, hyz.symm.trans hyr⟩⟩
    · rintro ⟨⟨hy, hyr⟩, ⟨hz, hzr⟩⟩
      exact ⟨⟨⟨hy, hz⟩, hyr.trans hzr.symm⟩, hyr⟩
  rw [heq, Finset.card_product, sq]

private lemma pin_cs_real (B : Finset ℝ²) (x : ℝ²) (hx : x ∈ B) :
    ((B.card - 1 : ℕ) : ℝ) ^ 2 ≤
      (((B.erase x).image (fun y => dist y x)).card : ℝ) *
      (((B.erase x ×ˢ B.erase x).filter (fun p => dist p.1 x = dist p.2 x)).card : ℝ) := by
  let D := (B.erase x).image (fun y => dist y x)
  have hsum_nat :
      ∑ r ∈ D, ((B.erase x).filter (fun y => dist y x = r)).card = B.card - 1 := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun y => dist y x) (t := D)
      (fun y hy => mem_image_of_mem _ hy), Finset.card_erase_of_mem hx]
  have hcs : (∑ r ∈ D, (((B.erase x).filter (fun y => dist y x = r)).card : ℝ)) ^ 2 ≤
      (D.card : ℝ) * ∑ r ∈ D, (((B.erase x).filter (fun y => dist y x = r)).card : ℝ) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := D)
      (f := fun r => (((B.erase x).filter (fun y => dist y x = r)).card : ℝ))
    simpa [nsmul_eq_mul] using h
  have hsum_real :
      (∑ r ∈ D, (((B.erase x).filter (fun y => dist y x = r)).card : ℝ)) =
        ((B.card - 1 : ℕ) : ℝ) := by exact_mod_cast hsum_nat
  have hsq_real :
      (∑ r ∈ D, (((B.erase x).filter (fun y => dist y x = r)).card : ℝ) ^ 2) =
        (((B.erase x ×ˢ B.erase x).filter (fun p => dist p.1 x = dist p.2 x)).card : ℝ) := by
    rw [card_dist_pairs_eq_sum_sq B x]
    push_cast
    rfl
  rw [← hsum_real, ← hsq_real]
  exact hcs

end OMA.P_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1_H2_R1_H1

open scoped EuclideanGeometry Classical in
theorem OMA.solution : OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1_H2_R1.H1 := by
  intro B
  let d : ℝ² → ℝ := fun x => (((B.erase x).image (fun y => dist y x)).card : ℝ)
  let e : ℝ² → ℝ := fun x =>
    (((B.erase x ×ˢ B.erase x).filter (fun p => dist p.1 x = dist p.2 x)).card : ℝ)
  have hsqrt : ∀ x ∈ B, ((B.card - 1 : ℕ) : ℝ) ≤ Real.sqrt (d x) * Real.sqrt (e x) := by
    intro x hx
    have hpin := OMA.P_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1_H2_R1_H1.pin_cs_real B x hx
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    have h1 := Real.sqrt_le_sqrt hpin
    rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h1
  have hsum_le : (B.card : ℝ) * ((B.card - 1 : ℕ) : ℝ) ≤
      ∑ x ∈ B, Real.sqrt (d x) * Real.sqrt (e x) := by
    calc (B.card : ℝ) * ((B.card - 1 : ℕ) : ℝ)
        = ∑ _x ∈ B, ((B.card - 1 : ℕ) : ℝ) := by simp
      _ ≤ ∑ x ∈ B, Real.sqrt (d x) * Real.sqrt (e x) := Finset.sum_le_sum hsqrt
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq B (fun x => Real.sqrt (d x)) (fun x => Real.sqrt (e x))
  have hd_sq : ∑ x ∈ B, Real.sqrt (d x) ^ 2 = ∑ x ∈ B, d x :=
    Finset.sum_congr rfl fun x _ => Real.sq_sqrt (Nat.cast_nonneg _)
  have he_sq : ∑ x ∈ B, Real.sqrt (e x) ^ 2 = ∑ x ∈ B, e x :=
    Finset.sum_congr rfl fun x _ => Real.sq_sqrt (Nat.cast_nonneg _)
  rw [hd_sq, he_sq] at hcs2
  have hreal : ((B.card : ℝ) * ((B.card - 1 : ℕ) : ℝ)) ^ 2 ≤
      (∑ x ∈ B, d x) * (∑ x ∈ B, e x) :=
    (pow_le_pow_left₀ (by positivity) hsum_le 2).trans hcs2
  have hreal' : (((B.card ^ 2 * (B.card - 1) ^ 2 : ℕ) : ℝ)) ≤
      (((∑ x ∈ B, ((B.erase x).image (fun y => dist y x)).card) *
        (∑ x ∈ B, ((B.erase x ×ˢ B.erase x).filter (fun p => dist p.1 x = dist p.2 x)).card) : ℕ) : ℝ) := by
    push_cast
    simpa [d, e, mul_pow] using hreal
  exact_mod_cast hreal'

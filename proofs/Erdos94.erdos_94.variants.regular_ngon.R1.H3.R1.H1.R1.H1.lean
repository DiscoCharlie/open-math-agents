import OMAReductions.R_Erdos94_erdos_94_variants_regular_ngon_R1_H3_R1_H1_R1

open Finset EuclideanGeometry
open scoped Classical BigOperators EuclideanGeometry

private lemma regularNGon_card {q : ℕ} (hq : 0 < q) :
    (Erdos94.regularNGon q).card = q := by
  unfold Erdos94.regularNGon
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  have ha' : a < q := Finset.mem_range.mp (Finset.mem_coe.mp ha)
  have hb' : b < q := Finset.mem_range.mp (Finset.mem_coe.mp hb)
  have hcos : Real.cos (2 * Real.pi * a / q) = Real.cos (2 * Real.pi * b / q) := by
    have h0 := congrArg (fun v : ℝ² => v 0) hab
    simpa using h0
  have hsin : Real.sin (2 * Real.pi * a / q) = Real.sin (2 * Real.pi * b / q) := by
    have h1 := congrArg (fun v : ℝ² => v 1) hab
    simpa using h1
  have hexp : Complex.exp ((2 * Real.pi * a / q : ℝ) * Complex.I) =
      Complex.exp ((2 * Real.pi * b / q : ℝ) * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, hcos, hsin]
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨k, hk⟩ := hexp
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.intCast_im, Complex.intCast_re,
    Complex.re_ofNat, Complex.im_ofNat,
    mul_one, mul_zero, add_zero, zero_mul, zero_add, sub_zero] at him
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hdiff : ((a : ℝ) - (b : ℝ)) / (q : ℝ) = (k : ℝ) := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h1 : 2 * Real.pi * (((a : ℝ) - (b : ℝ)) / (q : ℝ)) = 2 * Real.pi * (k : ℝ) := by
      have hmul : 2 * Real.pi * (a : ℝ) / (q : ℝ) - 2 * Real.pi * (b : ℝ) / (q : ℝ) =
          (k : ℝ) * (2 * Real.pi) := by linarith
      calc 2 * Real.pi * (((a : ℝ) - (b : ℝ)) / (q : ℝ))
          = 2 * Real.pi * (a : ℝ) / (q : ℝ) - 2 * Real.pi * (b : ℝ) / (q : ℝ) := by ring
        _ = (k : ℝ) * (2 * Real.pi) := hmul
        _ = 2 * Real.pi * (k : ℝ) := by ring
    exact mul_left_cancel₀ h2pi h1
  have hlt1 : (k : ℝ) < 1 := by
    rw [← hdiff, div_lt_one hqpos]
    have haR : (a : ℝ) < (q : ℝ) := by exact_mod_cast ha'
    have hbR : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    linarith
  have hgt_neg1 : (-1 : ℝ) < (k : ℝ) := by
    rw [← hdiff, lt_div_iff₀ hqpos]
    have hbR : (b : ℝ) < (q : ℝ) := by exact_mod_cast hb'
    have haR : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    linarith
  have hk0 : k = 0 := by
    have hk_lt : k < 1 := by exact_mod_cast hlt1
    have hk_gt : -1 < k := by exact_mod_cast hgt_neg1
    omega
  rw [hk0, Int.cast_zero, div_eq_zero_iff] at hdiff
  have habR : (a : ℝ) = (b : ℝ) := by
    rcases hdiff with h | h
    · linarith
    · exact (hqpos.ne' h).elim
  exact_mod_cast habR

theorem OMA.solution : OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1_H3_R1_H1_R1.H1 := by
  intro n q P f c hP hq hc hsim hsub hle2q
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h0 : dist (f x) (f y) = 0 := by rw [hxy, dist_self]
    rw [hsim] at h0
    have hd : dist x y = 0 := (mul_eq_zero.mp h0).resolve_left hc.ne'
    exact dist_eq_zero.mp hd
  have hqn : q ≤ n := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf_inj, regularNGon_card (by omega), hP] at h1
    exact h1
  have hn : 1048576 ≤ n := le_trans hq hqn
  refine ⟨⟨hn, hqn, by omega⟩, fun hnat => ?_⟩
  have hsum_cast : ((∑ u ∈ distanceSet P, (distanceMultiplicity P u) ^ 2 : ℕ) : ℝ) =
      ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 := by
    push_cast
    rfl
  by_cases hodd : n % 2 = 1
  · simp only [hodd, ↓reduceIte] at hnat ⊢
    have hnatR : (4 : ℝ) * (∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2) ≤
        ((2 * n ^ 2 * (n - 1) : ℕ) : ℝ) := by
      rw [← hsum_cast]
      exact_mod_cast hnat
    have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hrhs : ((2 * n ^ 2 * (n - 1) : ℕ) : ℝ) = 2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
      push_cast [hsub1]
      ring
    linarith
  · simp only [hodd, ↓reduceIte] at hnat ⊢
    have hnatR : (4 : ℝ) * (∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2) ≤
        ((2 * n ^ 3 - 3 * n ^ 2 : ℕ) : ℝ) := by
      rw [← hsum_cast]
      exact_mod_cast hnat
    have hle : 3 * n ^ 2 ≤ 2 * n ^ 3 := by nlinarith
    have hrhs : ((2 * n ^ 3 - 3 * n ^ 2 : ℕ) : ℝ) = 2 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 := by
      rw [Nat.cast_sub hle]
      push_cast
      ring
    linarith

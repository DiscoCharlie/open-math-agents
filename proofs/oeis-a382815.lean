import OMAStatements.S_oeis_a382815
import Mathlib

namespace OMA.P382815
open OMA.S_oeis_a382815

lemma irr (m : ℕ) : Irrational (x m) := by
  induction m with
  | zero => simpa [x] using irrational_pi.div_natCast (m := 2) (by norm_num)
  | succ m ih => simpa [x] using (ih.sub_intCast ⌊x m⌋).inv

lemma one_le_x (m : ℕ) : 1 ≤ x m := by
  cases m with
  | zero => show 1 ≤ Real.pi / 2; linarith [Real.pi_gt_three]
  | succ m =>
    show 1 ≤ (Int.fract (x m))⁻¹
    exact (one_le_inv₀ (Int.fract_pos.mpr ((irr m).ne_int _))).mpr (Int.fract_lt_one _).le

lemma one_le_c (m : ℕ) : 1 ≤ c m := Nat.le_floor (by simpa using one_le_x m)

noncomputable def D (m : ℕ) : ℝ := (-1) ^ (m + 1) * ((P m : ℝ) - (Q m : ℝ) * (Real.pi / 2))

lemma D_rec (m : ℕ) : D (m + 2) = D m - c m * D (m + 1) := by
  unfold D; change _ = _ - _ * _; rw [show P (m + 2) = c m * P (m + 1) + P m from rfl,
    show Q (m + 2) = c m * Q (m + 1) + Q m from rfl]; push_cast; ring

lemma D_nonneg (m : ℕ) : 0 ≤ D m := by
  have hinv : ∀ k, 0 < D (k + 1) ∧ D k = x k * D (k + 1) := fun k => by
    induction k with
    | zero => exact ⟨by norm_num [D, P, Q], by norm_num [D, P, Q, x]⟩
    | succ k ih =>
      have hf : 0 < Int.fract (x k) := Int.fract_pos.mpr ((irr k).ne_int _)
      have hc : (c k : ℝ) = x k - Int.fract (x k) := by
        have h1 : ((⌊x k⌋₊ : ℕ) : ℝ) = ((⌊x k⌋ : ℤ) : ℝ) := natCast_floor_eq_intCast_floor (zero_le_one.trans (one_le_x k))
        show ((⌊x k⌋₊ : ℕ) : ℝ) = _; rw [h1]; linarith [Int.self_sub_floor (x k)]
      have hD2 : D (k + 2) = Int.fract (x k) * D (k + 1) := by rw [D_rec, ih.2, hc]; ring
      exact ⟨hD2 ▸ mul_pos hf ih.1, by rw [hD2]; show D (k + 1) = (Int.fract (x k))⁻¹ * _; field_simp⟩
  cases m with
  | zero => rw [(hinv 0).2]; exact mul_nonneg (zero_le_one.trans (one_le_x 0)) (hinv 0).1.le
  | succ m => exact (hinv m).1.le

lemma D_le (m : ℕ) : (c m : ℝ) * D (m + 1) ≤ D m := by linarith [D_nonneg (m + 2), D_rec m]

lemma abs_eq (m a b : ℕ) :
    |((a * P m + b * P (m + 1) : ℕ) : ℝ) - ((a * Q m + b * Q (m + 1) : ℕ) : ℝ) * (Real.pi / 2)|
      = |(a : ℝ) * D m - b * D (m + 1)| := by
  push_cast; unfold D; rw [pow_succ _ (m + 1)]
  rcases neg_one_pow_eq_or ℝ (m + 1) with h | h
  · rw [h]; congr 1; ring
  · rw [h, ← abs_neg]; congr 1; ring

def Good (p q : ℕ) : Prop :=
  ∃ m i : ℕ, 1 ≤ i ∧ i ≤ c m ∧ Odd (Q m + i * Q (m + 1)) ∧ P m + i * P (m + 1) ≤ p ∧
    |((P m + i * P (m + 1) : ℕ) : ℝ) - ((Q m + i * Q (m + 1) : ℕ) : ℝ) * (Real.pi / 2)|
      ≤ |(p : ℝ) - (q : ℝ) * (Real.pi / 2)|

lemma L1 (m a b i : ℕ) (ha : 1 ≤ a) (hi1 : 1 ≤ i) (hi2 : i ≤ c m) (hib : i ≤ b)
    (hb : b + c m ≤ i + a * c m) (hodd : Odd (Q m + i * Q (m + 1))) :
    Good (a * P m + b * P (m + 1)) (a * Q m + b * Q (m + 1)) := by
  refine ⟨m, i, hi1, hi2, hodd, Nat.add_le_add (Nat.le_mul_of_pos_left _ ha) (Nat.mul_le_mul_right _ hib), ?_⟩
  have e1 := abs_eq m 1 i; simp only [one_mul, Nat.cast_one] at e1; rw [e1, abs_eq]
  have hD := D_le m; have hD0 := D_nonneg (m + 1)
  have hi2' : (i : ℝ) ≤ c m := by exact_mod_cast hi2
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (b : ℝ) + c m ≤ i + a * c m := by exact_mod_cast hb
  rw [abs_of_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr hi2') hD0])]
  exact (by nlinarith [mul_le_mul_of_nonneg_right hb' hD0, mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr ha')] :
    D m - i * D (m + 1) ≤ a * D m - b * D (m + 1)).trans (le_abs_self _)

lemma L2 (m a b : ℕ) (hb1 : 1 ≤ b) (hb : b + 1 ≤ a * c (m + 1)) (hodd : Odd (Q (m + 1 + 1))) :
    Good (a * P (m + 1) + b * P (m + 1 + 1)) (a * Q (m + 1) + b * Q (m + 1 + 1)) := by
  have eP : P m + c m * P (m + 1) = 0 * P (m + 1) + 1 * P (m + 1 + 1) := by
    rw [show P (m + 1 + 1) = c m * P (m + 1) + P m from rfl]; ring
  have eQ : Q m + c m * Q (m + 1) = 0 * Q (m + 1) + 1 * Q (m + 1 + 1) := by
    rw [show Q (m + 1 + 1) = c m * Q (m + 1) + Q m from rfl]; ring
  refine ⟨m, c m, one_le_c m, le_rfl, by rw [eQ]; simpa using hodd, ?_, ?_⟩
  · rw [eP]; have := Nat.mul_le_mul_right (P (m + 1 + 1)) hb1; omega
  · rw [eP, eQ, abs_eq (m + 1) 0 1, abs_eq (m + 1) a b]
    have hD := D_le (m + 1); have hD2 : 0 ≤ D (m + 1 + 1) := D_nonneg (m + 2)
    have hb' : (b : ℝ) + 1 ≤ a * c (m + 1) := by exact_mod_cast hb
    rw [show |((0 : ℕ) : ℝ) * D (m + 1) - ((1 : ℕ) : ℝ) * D (m + 1 + 1)| = D (m + 1 + 1) by
      rw [show ((0 : ℕ) : ℝ) * D (m + 1) - ((1 : ℕ) : ℝ) * D (m + 1 + 1) = -D (m + 1 + 1) by push_cast; ring, abs_neg, abs_of_nonneg hD2]]
    exact (by nlinarith [mul_le_mul_of_nonneg_right hb' hD2] : D (m + 1 + 1) ≤ a * D (m + 1) - b * D (m + 1 + 1)).trans (le_abs_self _)

lemma descent (n : ℕ) : ∀ m a b : ℕ, a + b ≤ n → 1 ≤ a → 1 ≤ b → Odd (a * Q m + b * Q (m + 1)) →
    Good (a * P m + b * P (m + 1)) (a * Q m + b * Q (m + 1)) := by
  induction n with
  | zero => intro m a b h ha hb; omega
  | succ n ih =>
    intro m a b h ha hb hodd
    have hc := one_le_c m; have hCM : c m ≤ a * c m := Nat.le_mul_of_pos_left _ ha
    by_cases hlt : a * c m < b
    · obtain ⟨d, hd⟩ : ∃ d, b = a * c m + d + 1 := ⟨b - a * c m - 1, by omega⟩
      have eP : (d + 1) * P (m + 1) + a * P (m + 1 + 1) = a * P m + b * P (m + 1) := by
        rw [show P (m + 1 + 1) = c m * P (m + 1) + P m from rfl, hd]; ring
      have eQ : (d + 1) * Q (m + 1) + a * Q (m + 1 + 1) = a * Q m + b * Q (m + 1) := by
        rw [show Q (m + 1 + 1) = c m * Q (m + 1) + Q m from rfl, hd]; ring
      simpa only [eP, eQ] using ih (m + 1) (d + 1) a (by omega) (by omega) ha (eQ.symm ▸ hodd)
    · rw [Nat.not_lt] at hlt
      rcases Nat.even_or_odd (Q (m + 1)) with hB | hB
      · have hpar (i : ℕ) : Odd (Q m + i * Q (m + 1)) := by
          have h3 : Odd (a * Q m) := (Nat.even_or_odd _).resolve_left fun h3 => Nat.not_even_iff_odd.mpr hodd (h3.add (hB.mul_left b))
          exact (Nat.odd_mul.mp h3).2.add_even (hB.mul_left i)
        by_cases hbc : b ≤ c m
        · exact L1 m a b b ha hb hbc le_rfl (by omega) (hpar b)
        · exact L1 m a b (c m) ha hc le_rfl (by omega) (by omega) (hpar _)
      · rcases Nat.even_or_odd (Q m) with hA | hA
        · have hbodd : Odd b := (Nat.odd_mul.mp <| (Nat.even_or_odd _).resolve_left fun h3 =>
            Nat.not_even_iff_odd.mpr hodd ((hA.mul_left a).add h3)).1
          have hpar (i : ℕ) (hi : Odd i) : Odd (Q m + i * Q (m + 1)) := hA.add_odd (hi.mul hB)
          by_cases hbc : b ≤ c m
          · exact L1 m a b b ha hb hbc le_rfl (by omega) (hpar b hbodd)
          · rcases Nat.even_or_odd (c m) with ⟨t, ht⟩ | hC
            · obtain ⟨s, hs⟩ := hbodd
              have : a * c m = 2 * (a * t) := by rw [ht]; ring
              exact L1 m a b (c m - 1) ha (by omega) (by omega) (by omega) (by omega) (hpar _ ⟨t - 1, by omega⟩)
            · exact L1 m a b (c m) ha hc le_rfl (by omega) (by omega) (hpar _ hC)
        · have hab : Odd (a + b) := by
            rcases Nat.even_or_odd a with ha' | ha' <;> rcases Nat.even_or_odd b with hb' | hb'
            · exact absurd ((ha'.mul_right _).add (hb'.mul_right _)) (Nat.not_even_iff_odd.mpr hodd)
            · exact ha'.add_odd hb'
            · exact ha'.add_even hb'
            · exact absurd ((ha'.mul hA).add_odd (hb'.mul hB)) (Nat.not_even_iff_odd.mpr hodd)
          have hpar (i : ℕ) (hi : Even i) : Odd (Q m + i * Q (m + 1)) := hA.add_even (hi.mul_right _)
          by_cases hbc : b ≤ c m
          · rcases Nat.even_or_odd b with hbe | ⟨s, hs⟩
            · exact L1 m a b b ha hb hbc le_rfl (by omega) (hpar b hbe)
            · obtain ⟨u, hu⟩ := hab; have : 2 * c m ≤ a * c m := Nat.mul_le_mul_right _ (by omega)
              by_cases hb3 : 3 ≤ b
              · exact L1 m a b (b - 1) ha (by omega) (by omega) (by omega) (by omega) (hpar _ ⟨s, by omega⟩)
              · cases m with
                | zero => exact absurd (show Odd (0 : ℕ) from hB) (by decide)
                | succ m' => exact L2 m' a b hb (by omega) hB
          · rcases Nat.even_or_odd (c m) with hC | ⟨t, ht⟩
            · exact L1 m a b (c m) ha hc le_rfl (by omega) (by omega) (hpar _ hC)
            · obtain ⟨u, hu⟩ := hab; have : a * c m = 2 * (a * t) + a := by rw [ht]; ring
              by_cases hc3 : 3 ≤ c m
              · exact L1 m a b (c m - 1) ha (by omega) (by omega) (by omega) (by omega) (hpar _ ⟨t, by omega⟩)
              · have : a * c m = a := by rw [show c m = 1 by omega, mul_one]
                cases m with
                | zero => exact absurd (show Odd (0 : ℕ) from hB) (by decide)
                | succ m' => exact L2 m' a b hb (by omega) hB

end OMA.P382815

open OMA.S_oeis_a382815 OMA.P382815 in
theorem OMA.solution : type_of% @OMA.S_oeis_a382815.main := fun k ⟨hk1, hrec⟩ => by
  have hpi := Real.pi_pos
  have hr1 : ((⌊(k : ℝ) / Real.pi⌋₊ : ℕ) : ℝ) * Real.pi ≤ k :=
    (le_div_iff₀ hpi).mp (Nat.floor_le (div_nonneg (Nat.cast_nonneg k) hpi.le))
  have hr2 : (k : ℝ) < (((⌊(k : ℝ) / Real.pi⌋₊ : ℕ) : ℝ) + 1) * Real.pi :=
    (div_lt_iff₀ hpi).mp (Nat.lt_floor_add_one ((k : ℝ) / Real.pi))
  generalize ⌊(k : ℝ) / Real.pi⌋₊ = r at hr1 hr2
  have hg := descent ((2 * r + 1) + k) 0 (2 * r + 1) k le_rfl (by omega) hk1 ⟨r, by simp [Q]⟩
  simp only [P, Q, mul_zero, zero_add, mul_one, add_zero] at hg
  obtain ⟨m, i, hi1, hi2, hodd, hle, habs⟩ := hg
  rcases hle.eq_or_lt with heq | hlt
  · exact ⟨m, i, hi1, hi2, heq.symm, hodd⟩
  · exfalso
    have hPpos : ∀ m, 1 ≤ P (m + 1) ∧ 1 ≤ P (m + 1 + 1) := fun m => by
      induction m with
      | zero => have := one_le_c 0; change 1 ≤ 1 ∧ 1 ≤ c 0 * 1 + 0; omega
      | succ m ih => exact ⟨ih.2, ih.1.trans (Nat.le_add_left _ _)⟩
    have hN1 : 1 ≤ P m + i * P (m + 1) := by have := (hPpos m).1; have := Nat.mul_le_mul_right (P (m + 1)) hi1; omega
    have hlt' := hrec _ hN1 hlt
    have hv : |(k : ℝ) - ((2 * r + 1 : ℕ) : ℝ) * (Real.pi / 2)| ≤ Real.pi / 2 := by
      rw [abs_le]; push_cast; constructor <;> nlinarith
    have abs_sin (y : ℝ) (q : ℕ) (hq : Odd q) : |Real.sin y| = |Real.cos (y - (q : ℝ) * (Real.pi / 2))| := by
      obtain ⟨t, rfl⟩ := hq
      rw [congrArg Real.sin (show y = (y - ((2 * t + 1 : ℕ) : ℝ) * (Real.pi / 2)) + t * Real.pi + Real.pi / 2 by push_cast; ring),
        Real.sin_add_pi_div_two, Real.cos_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hcos : |Real.sin (k : ℝ)| ≤ |Real.sin ((P m + i * P (m + 1) : ℕ) : ℝ)| := by
      rw [abs_sin k (2 * r + 1) ⟨r, rfl⟩, abs_sin _ _ hodd]
      have hv0 : 0 ≤ Real.cos |(k : ℝ) - ((2 * r + 1 : ℕ) : ℝ) * (Real.pi / 2)| :=
        Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [abs_nonneg ((k : ℝ) - ((2 * r + 1 : ℕ) : ℝ) * (Real.pi / 2))]) hv
      have hle' := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) habs
      simp only [Real.cos_abs] at hv0 hle'; rw [abs_of_nonneg hv0, abs_of_nonneg (hv0.trans hle')]; exact hle'
    exact absurd hlt' (not_lt.mpr <|
      (pow_le_pow_of_le_one (abs_nonneg _) (Real.abs_sin_le_one _) hlt.le).trans (pow_le_pow_left₀ (abs_nonneg _) hcos _))

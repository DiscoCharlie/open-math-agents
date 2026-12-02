import OMAStatements.S_oeis_a382122
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open OMA.S_oeis_a382122 PowerSeries Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a382122.main := by
  classical
  intro A C hA0 hC hSum
  have h2ps : (2 : PowerSeries (ZMod 2)) = 0 := by
    rw [← map_ofNat (PowerSeries.C (R := ZMod 2)), show (2 : ZMod 2) = 0 by decide, map_zero]
  have add_self (f : PowerSeries (ZMod 2)) : f + f = 0 := by rw [← two_mul, h2ps, zero_mul]
  have add_sq (f g : PowerSeries (ZMod 2)) : (f + g) ^ 2 = f ^ 2 + g ^ 2 := by
    linear_combination (f * g) * h2ps
  have coeff_sq (f : PowerSeries (ZMod 2)) (n : ℕ) :
      coeff n (f ^ 2) = if Even n then coeff (n / 2) f else 0 := by
    have h : expand 2 (by decide) f = f ^ 2 := by
      simpa only [ZMod.frobenius_zmod, MvPowerSeries.map_id, RingHom.id_apply, expand] using
        (MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2) 2 (by decide) (f := f))
    rw [← h, coeff_expand]; simp only [even_iff_two_dvd]
  let u0 : PowerSeries (ZMod 2) := mk fun n => if ∃ k : ℕ, n = 2 ^ k then 1 else 0
  have hu0_quad : u0 + u0 ^ 2 = X := by
    ext n; rw [map_add, coeff_mk, coeff_sq, coeff_X]
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : ¬ ∃ k : ℕ, 0 = 2 ^ k := by rintro ⟨k, hk⟩; have := Nat.one_le_pow k 2 (by decide); omega
      simp [u0, h0]
    · by_cases hn1 : n = 1
      · subst hn1; simp [show ∃ k : ℕ, 1 = 2 ^ k from ⟨0, rfl⟩, show ¬ Even 1 by decide]
      · rw [if_neg hn1]
        by_cases hev : Even n
        · rw [if_pos hev, coeff_mk]
          have hiff : (∃ k : ℕ, n = 2 ^ k) ↔ (∃ k : ℕ, n / 2 = 2 ^ k) :=
            ⟨fun ⟨k, hk⟩ => by cases k with | zero => simp at hk; omega | succ k => exact ⟨k, by rw [hk, pow_succ']; omega⟩,
             fun ⟨k, hk⟩ => by rcases hev with ⟨m, rfl⟩; exact ⟨k + 1, by rw [pow_succ']; omega⟩⟩
          by_cases h : ∃ k : ℕ, n = 2 ^ k
          · rw [if_pos h, if_pos (hiff.mp h)]; decide
          · rw [if_neg h, if_neg (h ∘ hiff.mpr)]; decide
        · rw [if_neg hev, add_zero, if_neg]
          rintro ⟨k, hk⟩; cases k with
          | zero => simp at hk; omega
          | succ k => exact hev ⟨2 ^ k, by rw [hk, pow_succ']; omega⟩
  let φ := map (Int.castRingHom (ZMod 2))
  let B := Ring.inverse A
  have hAB : A * B = 1 := Ring.mul_inverse_cancel A (isUnit_iff_constantCoeff.mpr (by rw [hA0]; exact isUnit_one))
  let a2 := φ A; let b2 := φ B; let c2 := φ C
  have ha2b2 : a2 * b2 = 1 := by dsimp only [a2, b2]; rw [← map_mul, hAB, map_one]
  have hc2_eq : c2 = 1 + X * c2 ^ 2 := by
    simpa only [c2, φ, map_add, map_one, map_mul, map_pow, map_X] using congrArg φ hC
  have hc2_sum (n : ℕ) : coeff n c2 = ∑ k ∈ range (n + 1), coeff k (b2 ^ (n - k)) := by
    have h := congrArg (Int.castRingHom (ZMod 2)) (hSum n)
    rw [map_sum] at h
    have h1 : coeff n c2 = Int.castRingHom (ZMod 2) (coeff n C) := by dsimp only [c2, φ]; rw [coeff_map]
    rw [h1, ← h]; refine sum_congr rfl fun k _ => ?_
    have habs (z : ℤ) : ((|z| : ℤ) : ZMod 2) = (z : ZMod 2) := by
      rcases abs_choice z with h | h <;> rw [h]
      rw [Int.cast_neg]; generalize (z : ZMod 2) = x; revert x; decide
    change ((|coeff k (B ^ (n - k))| : ℤ) : ZMod 2) = _
    rw [habs]; change Int.castRingHom (ZMod 2) (coeff k (B ^ (n - k))) = _
    dsimp only [b2, φ]; rw [← coeff_map, map_pow]
  have hgeom : (1 + X * b2) * c2 = 1 := by
    ext n; rw [add_mul, one_mul, map_add, coeff_one, hc2_sum]
    rcases n with _ | m
    · simp [coeff_zero_X_mul]
    · rw [if_neg (by omega : m + 1 ≠ 0), mul_assoc, coeff_succ_X_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i b2 * coeff j c2)]
      have hterm2 : ∑ i ∈ range (m + 1), coeff i b2 * coeff (m - i) c2 =
          ∑ k ∈ range (m + 1), coeff k (b2 ^ (m + 1 - k)) := by
        have h1 : ∑ i ∈ range (m + 1), coeff i b2 * coeff (m - i) c2 =
            ∑ p ∈ (range (m + 1) ×ˢ range (m + 1)).filter (fun p => p.1 + p.2 ≤ m),
              coeff p.1 b2 * coeff p.2 (b2 ^ (m - p.1 - p.2)) := by
          rw [sum_filter, sum_product]
          refine sum_congr rfl fun i hi => ?_
          rw [mem_range] at hi; rw [hc2_sum (m - i), mul_sum, ← sum_filter]
          exact sum_congr (by ext j; simp only [mem_range, mem_filter]; omega) fun _ _ => rfl
        have h2 : ∑ k ∈ range (m + 1), coeff k (b2 ^ (m + 1 - k)) =
            ∑ p ∈ (range (m + 1) ×ˢ range (m + 1)).filter (fun p => p.1 + p.2 ≤ m),
              coeff p.1 b2 * coeff p.2 (b2 ^ (m - p.1 - p.2)) := by
          trans ∑ k ∈ range (m + 1), ∑ i ∈ range (k + 1), coeff i b2 * coeff (k - i) (b2 ^ (m - k))
          · refine sum_congr rfl fun k hk => ?_
            rw [mem_range] at hk
            rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ', coeff_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i b2 * coeff j (b2 ^ (m - k)))]
          · rw [sum_sigma']
            exact sum_nbij' (fun x => (x.2, x.1 - x.2)) (fun p => ⟨p.1 + p.2, p.1⟩)
              (fun ⟨k, i⟩ hx => by simp only [mem_sigma, mem_range, mem_filter, mem_product] at hx ⊢; omega)
              (fun ⟨i, j⟩ hp => by simp only [mem_filter, mem_product, mem_range, mem_sigma] at hp ⊢; omega)
              (fun ⟨k, i⟩ hx => by simp only [mem_sigma, mem_range] at hx; simp only [Sigma.mk.inj_iff, heq_eq_eq]; exact ⟨by omega, trivial⟩)
              (fun ⟨i, j⟩ _ => by simp)
              (fun ⟨k, i⟩ hx => by simp only [mem_sigma, mem_range] at hx; dsimp; rw [show m - i - (k - i) = m - k by omega])
        rw [h1, h2]
      rw [hterm2, sum_range_succ, Nat.sub_self, pow_zero, coeff_one, if_neg (by omega), add_zero]
      generalize ∑ k ∈ range (m + 1), coeff k (b2 ^ (m + 1 - k)) = x; revert x; decide
  have hc2_inv : (1 + X * c2) * c2 = 1 := by
    have : (1 + X * c2) * c2 = 1 + (X * c2 ^ 2 + X * c2 ^ 2) := by linear_combination hc2_eq
    rw [this, add_self, add_zero]
  have hb2_eq_c2 : b2 = c2 := by
    have h1 : 1 + X * b2 = 1 + X * c2 := by
      linear_combination (1 + X * c2) * hgeom - (1 + X * b2) * hc2_inv
    have hXb : X * b2 = X * c2 := by linear_combination h1
    ext n; simpa [coeff_succ_X_mul] using congrArg (coeff (n + 1)) hXb
  have ha2_eq : a2 = 1 + X * c2 := by
    linear_combination (1 + X * c2) * ha2b2 - a2 * (1 + X * c2) * hb2_eq_c2 - a2 * hc2_inv
  let u := X * c2
  have hu_quad : u + u ^ 2 = X := by
    have h1 : u = X + u ^ 2 := by
      dsimp only [u]; linear_combination X * hc2_eq
    have : u + u ^ 2 = X + (u ^ 2 + u ^ 2) := by linear_combination h1
    rw [this, add_self, add_zero]
  have hdiff : u + u0 = (u + u0) ^ 2 := by
    have h1 : (u + u0) + (u + u0) ^ 2 = 0 := by
      rw [add_sq]; linear_combination hu_quad + hu0_quad + add_self X
    linear_combination h1 - add_self ((u + u0) ^ 2)
  have hu_eq : u = u0 := by
    have hz (n : ℕ) : coeff n (u + u0) = 0 := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        rcases n with _ | m
        · have h0 : ¬ ∃ k : ℕ, 0 = 2 ^ k := by rintro ⟨k, hk⟩; have := Nat.one_le_pow k 2 (by decide); omega
          simp [u, u0, h0]
        · rw [show coeff (m + 1) (u + u0) = coeff (m + 1) ((u + u0) ^ 2) by rw [← hdiff], coeff_sq]
          split_ifs with hev
          · exact ih ((m + 1) / 2) (by omega)
          · rfl
    ext n; have h0 := hz n; rw [map_add] at h0
    exact (by decide : ∀ x y : ZMod 2, x + y = 0 → x = y) _ _ h0
  intro n hn
  have hodd (z : ℤ) : Odd z ↔ (z : ZMod 2) = 1 := by
    constructor
    · rintro ⟨k, rfl⟩; push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
    · intro h; rw [Int.odd_iff]; by_contra hne
      obtain ⟨k, rfl⟩ : (2 : ℤ) ∣ z := Int.dvd_of_emod_eq_zero (by omega)
      push_cast at h; rw [show (2 : ZMod 2) = 0 by decide, zero_mul] at h; exact absurd h (by decide)
  rw [hodd]
  have hc : ((coeff n A : ℤ) : ZMod 2) = coeff n u0 := by
    have h1 : coeff n a2 = coeff n (1 + u) := by rw [ha2_eq]
    rw [map_add, coeff_one, if_neg (by omega), zero_add, hu_eq] at h1
    rw [← h1]; dsimp only [a2, φ]; rw [coeff_map]; rfl
  rw [hc, coeff_mk]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

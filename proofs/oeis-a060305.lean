import OMAStatements.S_oeis_a060305
import Mathlib

namespace OMA.A060305
open OMA.S_oeis_a060305

abbrev R := QuadraticAlgebra ℤ 1 1
def φ : R := ⟨0, 1⟩

lemma phi_pow (k : ℕ) : φ ^ (k + 1) = (⟨(Nat.fib k : ℤ), (Nat.fib (k + 1) : ℤ)⟩ : R) := by
  induction k with
  | zero => simp [φ]
  | succ k ih => rw [pow_succ, ih, Nat.fib_add_two]; ext <;> simp [φ]

lemma dvd_iff (m : ℕ) (z : R) : (m : R) ∣ z ↔ (m : ℤ) ∣ z.re ∧ (m : ℤ) ∣ z.im :=
  ⟨fun ⟨w, hw⟩ => hw ▸ ⟨⟨w.re, by simp⟩, ⟨w.im, by simp⟩⟩,
   fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨⟨a, b⟩, by ext <;> simp [ha, hb]⟩⟩

noncomputable def D (m : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ (m : R) ∣ φ ^ k - 1}

lemma pisano_eq (m : ℕ) : pisano m = D m := by
  unfold pisano D; congr 1; ext k; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨hk, h1, h2⟩ => ⟨hk, ?_⟩, fun ⟨hk, h⟩ => ⟨hk, ?_⟩⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
    rw [phi_pow, dvd_iff]; simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_one, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_one, sub_zero]
    have hA : (m : ℤ) ∣ (Nat.fib (j + 1) : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero h1
    have hB : (m : ℤ) ∣ ((1 : ℕ) : ℤ) - ((Nat.fib j + Nat.fib (j + 1) : ℕ) : ℤ) :=
      (Nat.modEq_iff_dvd (n := m)).1 (by rwa [Nat.fib_add_two] at h2)
    have h5 := (dvd_neg (a := (m : ℤ))).2 (dvd_add hB hA)
    exact ⟨by rwa [show -(((1 : ℕ) : ℤ) - ((Nat.fib j + Nat.fib (j + 1) : ℕ) : ℤ) + (Nat.fib (j + 1) : ℤ)) = (Nat.fib j : ℤ) - 1 by push_cast; ring] at h5, hA⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
    rw [phi_pow, dvd_iff] at h; simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_one, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_one, sub_zero] at h
    refine ⟨Nat.mod_eq_zero_of_dvd (by exact_mod_cast h.2), ?_⟩
    rw [Nat.fib_add_two]; apply (Nat.modEq_iff_dvd (n := m)).2
    have h5 := (dvd_neg (a := (m : ℤ))).2 (dvd_add h.1 h.2)
    rwa [show -((Nat.fib j : ℤ) - 1 + (Nat.fib (j + 1) : ℤ)) = ((1 : ℕ) : ℤ) - ((Nat.fib j + Nat.fib (j + 1) : ℕ) : ℤ) by push_cast; ring] at h5

lemma D_spec {m : ℕ} (h : ∃ k, 0 < k ∧ (m : R) ∣ φ ^ k - 1) : 0 < D m ∧ (m : R) ∣ φ ^ D m - 1 :=
  Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ (m : R) ∣ φ ^ k - 1}) h

lemma D_le {m k : ℕ} (hk : 0 < k) (h : (m : R) ∣ φ ^ k - 1) : D m ≤ k :=
  Nat.sInf_le (s := {k : ℕ | 0 < k ∧ (m : R) ∣ φ ^ k - 1}) ⟨hk, h⟩

lemma D_dvd {m k : ℕ} (hne : ∃ k, 0 < k ∧ (m : R) ∣ φ ^ k - 1) (h : (m : R) ∣ φ ^ k - 1) : D m ∣ k := by
  obtain ⟨hd0, hd⟩ := D_spec hne
  have h1 : (m : R) ∣ φ ^ (D m * (k / D m)) - 1 :=
    hd.trans (by simpa [one_pow, ← pow_mul] using sub_dvd_pow_sub_pow (φ ^ D m) 1 (k / D m))
  have h2 : (m : R) ∣ φ ^ (D m * (k / D m) + k % D m) - 1 := by rwa [Nat.div_add_mod]
  have hu : (φ - 1) ^ (D m * (k / D m)) * φ ^ (D m * (k / D m)) = 1 := by
    rw [← mul_pow, show (φ - 1) * φ = 1 by ext <;> simp [φ, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one], one_pow]
  have h3 : (m : R) ∣ φ ^ (k % D m) - 1 := by
    rw [show φ ^ (k % D m) - 1 = (φ - 1) ^ (D m * (k / D m)) * ((φ ^ (D m * (k / D m) + k % D m) - 1) - (φ ^ (D m * (k / D m)) - 1)) by
      rw [show (φ - 1) ^ (D m * (k / D m)) * ((φ ^ (D m * (k / D m) + k % D m) - 1) - (φ ^ (D m * (k / D m)) - 1)) =
        ((φ - 1) ^ (D m * (k / D m)) * φ ^ (D m * (k / D m))) * (φ ^ (k % D m) - 1) by ring, hu, one_mul]]
    exact (dvd_sub h2 h1).mul_left _
  by_contra hnd
  have h4 := D_le (Nat.pos_of_ne_zero fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)) h3
  have h5 := Nat.mod_lt k hd0; omega

lemma main_ind {p : ℕ} (hp : p.Prime) (hW : D (p ^ 2) ≠ D p) (e : ℕ) (he : 1 ≤ e) :
    (∃ k, 0 < k ∧ ((p ^ e : ℕ) : R) ∣ φ ^ k - 1) ∧ D (p ^ e) = D p * p ^ (e - 1) ∧
      ¬ ((p ^ (e + 1) : ℕ) : R) ∣ φ ^ D (p ^ e) - 1 := by
  induction e, he using Nat.le_induction with
  | base =>
    have hne1 : ∃ k, 0 < k ∧ ((p : ℕ) : R) ∣ φ ^ k - 1 := by
      by_contra hemp
      have hS1 : {k : ℕ | 0 < k ∧ ((p : ℕ) : R) ∣ φ ^ k - 1} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun k hk => hemp ⟨k, hk⟩
      have hS2 : {k : ℕ | 0 < k ∧ ((p ^ 2 : ℕ) : R) ∣ φ ^ k - 1} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun k hk => hemp ⟨k, hk.1, (Nat.cast_dvd_cast (dvd_pow_self p two_ne_zero)).trans hk.2⟩
      apply hW; unfold D; rw [hS1, hS2]
    rw [pow_one]; refine ⟨hne1, by simp, fun h => ?_⟩
    have hd1 := D_spec hne1; have hd2 := D_spec ⟨D p, hd1.1, h⟩
    exact hW (le_antisymm (D_le hd1.1 h) (D_le hd2.1 ((Nat.cast_dvd_cast (dvd_pow_self p two_ne_zero)).trans hd2.2)))
  | succ e he ih =>
    obtain ⟨hne, hDe, hnl⟩ := ih; have hd := D_spec hne
    have hlift : ((p ^ (e + 1) : ℕ) : R) ∣ φ ^ (p * D (p ^ e)) - 1 := by
      obtain ⟨z, hz⟩ := hd.2
      have hφ : φ ^ D (p ^ e) = 1 + (p : R) ^ e * z := by linear_combination (by rw [hz]; push_cast; ring : φ ^ D (p ^ e) - 1 = (p : R) ^ e * z)
      obtain ⟨w, hw⟩ := sq_dvd_add_pow_sub_sub ((p : R) ^ e * z) 1 p; simp only [one_pow, one_mul] at hw
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      refine ⟨z + (p : R) ^ e' * z ^ 2 * w, ?_⟩; rw [mul_comm p, pow_mul, hφ]; push_cast; linear_combination hw
    have hne' : ∃ k, 0 < k ∧ ((p ^ (e + 1) : ℕ) : R) ∣ φ ^ k - 1 := ⟨p * D (p ^ e), Nat.mul_pos hp.pos hd.1, hlift⟩
    have hd' := D_spec hne'
    obtain ⟨c, hc⟩ := D_dvd hne ((Nat.cast_dvd_cast (pow_dvd_pow p (Nat.le_succ e))).trans hd'.2)
    have h2 := D_dvd hne' hlift; rw [hc, mul_comm p] at h2
    have hDe' : D (p ^ (e + 1)) = p * D (p ^ e) := by
      rcases (Nat.dvd_prime hp).1 ((Nat.mul_dvd_mul_iff_left hd.1).1 h2) with rfl | rfl
      · exfalso; rw [mul_one] at hc; exact hnl (hc ▸ hd'.2)
      · rw [hc, mul_comm]
    refine ⟨hne', ?_, ?_⟩
    · rw [hDe', hDe]; obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩; simp only [Nat.add_sub_cancel]; ring
    · rw [hDe']
      by_cases hcase : p ≠ 2 ∨ 2 ≤ e
      · obtain ⟨z, hz⟩ := hd.2
        have hzp : ¬ ((p : ℕ) : R) ∣ z := fun ⟨t, ht⟩ => hnl ⟨t, by rw [hz, ht]; push_cast; ring⟩
        have hφ : φ ^ D (p ^ e) = 1 + (p : R) ^ e * z := by linear_combination (by rw [hz]; push_cast; ring : φ ^ D (p ^ e) - 1 = (p : R) ^ e * z)
        have hexp : ∃ T : R, φ ^ (p * D (p ^ e)) - 1 = (p : R) ^ (e + 1) * z + (p : R) ^ (e + 2) * T := by
          rcases hcase with hodd | he2
          · have hp3 : 3 ≤ p := by have := hp.two_le; omega
            obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
            have hcube (y : R) : ∃ V : R, (1 + y) ^ (q + 3) = 1 + ((q + 3 : ℕ) : R) * y + (((q + 3).choose 2 : ℕ) : R) * y ^ 2 + y ^ 3 * V := by
              refine ⟨∑ m ∈ Finset.range (q + 1), y ^ m * (((q + 3).choose (m + 3) : ℕ) : R), ?_⟩
              rw [add_comm 1 y, add_pow, Finset.sum_range_succ' _ (q + 3), Finset.sum_range_succ' _ (q + 2),
                Finset.sum_range_succ' _ (q + 1), Finset.mul_sum]
              have hs : ∑ m ∈ Finset.range (q + 1), y ^ (m + 1 + 1 + 1) * 1 ^ (q + 3 - (m + 1 + 1 + 1)) * (((q + 3).choose (m + 1 + 1 + 1) : ℕ) : R) =
                  ∑ m ∈ Finset.range (q + 1), y ^ 3 * (y ^ m * (((q + 3).choose (m + 3) : ℕ) : R)) :=
                Finset.sum_congr rfl fun m _ => by rw [one_pow, mul_one, show m + 1 + 1 + 1 = m + 3 by ring]; ring
              rw [hs]; simp only [zero_add, show (1 : ℕ) + 1 = 2 from rfl, pow_zero, pow_one, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one]; ring
            obtain ⟨V, hV⟩ := hcube (((q + 3 : ℕ) : R) ^ e * z)
            obtain ⟨c2, hc2⟩ := hp.dvd_choose_self (by norm_num : (2 : ℕ) ≠ 0) (by omega : 2 < q + 3)
            obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
            refine ⟨(c2 : R) * ((q + 3 : ℕ) : R) ^ e' * z ^ 2 + ((q + 3 : ℕ) : R) ^ (2 * e') * z ^ 3 * V, ?_⟩
            rw [mul_comm (q + 3), pow_mul, hφ, hV, hc2]; push_cast; ring
          · obtain ⟨w, hw⟩ := sq_dvd_add_pow_sub_sub ((p : R) ^ e * z) 1 p; simp only [one_pow, one_mul] at hw
            obtain ⟨e', rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
            refine ⟨(p : R) ^ e' * z ^ 2 * w, ?_⟩; rw [mul_comm p, pow_mul, hφ]; linear_combination hw
        obtain ⟨T, hT⟩ := hexp; intro hdiv; apply hzp
        have h1 : ((p ^ (e + 1 + 1) : ℕ) : R) ∣ (p : R) ^ (e + 1) * z := by
          have h3 := dvd_sub hdiv (show ((p ^ (e + 1 + 1) : ℕ) : R) ∣ (p : R) ^ (e + 2) * T from ⟨T, by push_cast; ring⟩)
          rw [hT] at h3; simpa using h3
        rw [dvd_iff] at h1 ⊢; rw [← Nat.cast_pow] at h1; simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, zero_mul, mul_zero, add_zero, zero_add] at h1
        have hpe : ((p ^ (e + 1) : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos (e + 1)).ne'
        rw [show ((p ^ (e + 1 + 1) : ℕ) : ℤ) = ((p ^ (e + 1) : ℕ) : ℤ) * (p : ℤ) by push_cast; ring] at h1
        exact ⟨(mul_dvd_mul_iff_left hpe).1 h1.1, (mul_dvd_mul_iff_left hpe).1 h1.2⟩
      · obtain rfl : p = 2 := by by_contra h; exact hcase (Or.inl h)
        obtain rfl : e = 1 := by have : ¬ 2 ≤ e := fun h => hcase (Or.inr h); omega
        have e3 : φ ^ 3 = (⟨1, 2⟩ : R) := by have h := phi_pow 2; norm_num at h; exact h
        have e6 : φ ^ 6 = (⟨5, 8⟩ : R) := by have h := phi_pow 5; norm_num at h; exact h
        have h3 : ((2 ^ 1 : ℕ) : R) ∣ φ ^ 3 - 1 := by
          rw [dvd_iff, e3]; simp [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_one, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_one]
        rcases (Nat.dvd_prime Nat.prime_three).1 (D_dvd hne h3) with h1 | h1
        · have h4 := hd.2; rw [h1, pow_one, dvd_iff] at h4; have h5 := h4.1; simp [φ, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_one] at h5
        · rw [h1]; intro h; rw [show 2 * 3 = 6 from rfl, e6, dvd_iff] at h
          have h5 := h.1; simp [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_one] at h5

end OMA.A060305

open OMA.S_oeis_a060305 OMA.A060305 in
theorem OMA.solution : type_of% @OMA.S_oeis_a060305.main := fun hW n k _ hk => by
  have hp : (prime n).Prime := Nat.prime_nth_prime _
  have hW' : D (prime n ^ 2) ≠ D (prime n) := by rw [← pisano_eq, ← pisano_eq]; exact hW _ hp
  show pisano (prime n ^ k) = pisano (prime n) * prime n ^ (k - 1)
  rw [pisano_eq, pisano_eq]; exact (main_ind hp hW' k hk).2.1

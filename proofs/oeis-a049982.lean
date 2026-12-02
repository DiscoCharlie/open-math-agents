import OMAStatements.S_oeis_a049982

namespace OMA.P049982
open Finset OMA.S_oeis_a049982

private abbrev G (n k : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter fun p => 2 * k * p.1 + p.2 * k * (k - 1) = 2 * n

private lemma odd_k {n k : ℕ} (hk : Odd k) (h2 : 2 ≤ k) (hn : 1 ≤ n) :
    (G n k).card = if k ∣ n then 2 * (n - k) / (k * (k - 1)) else 0 := by
  obtain ⟨h, rfl⟩ := hk; have hh : 1 ≤ h := by omega
  split_ifs with hd
  · obtain ⟨q, rfl⟩ := hd
    have hq : 1 ≤ q := by rcases Nat.eq_zero_or_pos q with rfl | h0; simp at hn; exact h0
    have hqn : q ≤ (2 * h + 1) * q := by nlinarith
    have key (a d : ℕ) : 2 * (2 * h + 1) * a + d * (2 * h + 1) * (2 * h + 1 - 1) = 2 * ((2 * h + 1) * q) ↔ a + d * h = q := by
      rw [show 2 * (2 * h + 1) * a + d * (2 * h + 1) * (2 * h + 1 - 1) = (2 * (2 * h + 1)) * (a + d * h) by
            rw [show 2 * h + 1 - 1 = 2 * h by omega]; ring,
          show 2 * ((2 * h + 1) * q) = (2 * (2 * h + 1)) * q by ring]
      exact Nat.mul_right_inj (by omega)
    have hcard : (G ((2 * h + 1) * q) (2 * h + 1)).card = (q - 1) / h := by
      rw [← show (Icc 1 ((q - 1) / h)).card = (q - 1) / h by simp]
      refine card_bij' (fun p _ => p.2) (fun d _ => (q - d * h, d))
        (fun p hp => by
          simp only [mem_filter, mem_product, mem_Icc, key] at hp ⊢
          exact ⟨hp.1.2.1, (Nat.le_div_iff_mul_le hh).2 (by omega)⟩)
        (fun d hd => by
          simp only [mem_filter, mem_product, mem_Icc, key] at hd ⊢
          have := (Nat.le_div_iff_mul_le hh).1 hd.2; have := Nat.le_mul_of_pos_right d hh
          exact ⟨⟨⟨by omega, by omega⟩, hd.1, by omega⟩, by omega⟩)
        (fun p hp => by simp only [mem_filter, key] at hp; ext <;> simp; omega) fun _ _ => rfl
    rw [hcard, show 2 * ((2 * h + 1) * q - (2 * h + 1)) = (2 * (2 * h + 1)) * (q - 1) by rw [Nat.mul_sub, Nat.mul_sub]; ring_nf,
      show (2 * h + 1) * (2 * h + 1 - 1) = (2 * (2 * h + 1)) * h by rw [show 2 * h + 1 - 1 = 2 * h by omega]; ring,
      Nat.mul_div_mul_left _ _ (by omega)]
  · refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun p hp => hd ?_)
    simp only [mem_filter] at hp
    have e1 : 2 * (2 * h + 1) * p.1 + p.2 * (2 * h + 1) * (2 * h + 1 - 1) = 2 * ((2 * h + 1) * (p.1 + p.2 * h)) := by
      rw [show 2 * h + 1 - 1 = 2 * h by omega]; ring
    rw [e1] at hp; exact ⟨_, (Nat.mul_left_cancel (by norm_num) hp.2).symm⟩

private abbrev F2 (n m : ℕ) :=
  if Even (n / m) then (n - 2 * m) / (2 * m * (2 * m - 1)) else (n + 2 * m * m - 3 * m) / (2 * m * (2 * m - 1))

private lemma even_k {n m : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (G n (2 * m)).card = if m ∣ n then F2 n m else 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  split_ifs with hd
  · obtain ⟨q, rfl⟩ := hd
    have hq : 1 ≤ q := by rcases Nat.eq_zero_or_pos q with rfl | h0; simp at hn; exact h0
    have hdiv : (j + 1) * q / (j + 1) = q := Nat.mul_div_cancel_left q (by omega)
    have hden : 2 * (j + 1) * (2 * (j + 1) - 1) = (2 * (j + 1)) * (2 * j + 1) := by rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
    have key (q a d : ℕ) : 2 * (2 * (j + 1)) * a + d * (2 * (j + 1)) * (2 * (j + 1) - 1) = 2 * ((j + 1) * q) ↔ 2 * a + 2 * (d * j) + d = q := by
      rw [show 2 * (2 * (j + 1)) * a + d * (2 * (j + 1)) * (2 * (j + 1) - 1) = (2 * (j + 1)) * (2 * a + 2 * (d * j) + d) by
            rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]; ring,
          show 2 * ((j + 1) * q) = (2 * (j + 1)) * q by ring]
      exact Nat.mul_right_inj (by omega)
    rcases Nat.even_or_odd' q with ⟨r, rfl | rfl⟩
    · have hr : 1 ≤ r := by omega
      have hrn : 2 * r ≤ (j + 1) * (2 * r) := by nlinarith
      have hcard : (G ((j + 1) * (2 * r)) (2 * (j + 1))).card = (r - 1) / (2 * j + 1) := by
        rw [← show (Icc 1 ((r - 1) / (2 * j + 1))).card = (r - 1) / (2 * j + 1) by simp]
        refine card_bij' (fun p _ => p.2 / 2) (fun e _ => (r - e * (2 * j + 1), 2 * e))
          (fun p hp => by
            simp only [mem_filter, mem_product, mem_Icc, key] at hp ⊢
            obtain ⟨e, he⟩ : ∃ e, p.2 = 2 * e := ⟨p.2 / 2, by omega⟩
            rw [he] at hp ⊢; have : 2 * e * j = 2 * (e * j) := by ring
            have : e * (2 * j + 1) = 2 * (e * j) + e := by ring
            rw [show 2 * e / 2 = e by omega]; exact ⟨by omega, (Nat.le_div_iff_mul_le (by omega)).2 (by omega)⟩)
          (fun e he => by
            simp only [mem_filter, mem_product, mem_Icc, key] at he ⊢
            have := (Nat.le_div_iff_mul_le (by omega)).1 he.2
            have : e * (2 * j + 1) = 2 * (e * j) + e := by ring
            have : 2 * e * j = 2 * (e * j) := by ring
            exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩)
          (fun ⟨a, d⟩ hp => by
            simp only [mem_filter, key] at hp; obtain ⟨e, rfl⟩ : ∃ e, d = 2 * e := ⟨d / 2, by omega⟩
            have : e * (2 * j + 1) = 2 * (e * j) + e := by ring
            have : 2 * e * j = 2 * (e * j) := by ring
            rw [show 2 * e / 2 = e by omega]; ext <;> simp only; omega) fun _ _ => by simp
      rw [hcard, F2, hdiv, if_pos (even_two_mul r), hden,
        show (j + 1) * (2 * r) - 2 * (j + 1) = (2 * (j + 1)) * (r - 1) by rw [Nat.mul_sub]; ring_nf,
        Nat.mul_div_mul_left _ _ (by omega)]
    · have hrn : 2 * r + 1 ≤ (j + 1) * (2 * r + 1) := by nlinarith
      have hcard : (G ((j + 1) * (2 * r + 1)) (2 * (j + 1))).card = (r + j) / (2 * j + 1) := by
        rw [← show (range ((r + j) / (2 * j + 1))).card = (r + j) / (2 * j + 1) by simp]
        refine card_bij' (fun p _ => p.2 / 2) (fun e _ => (r - j - e * (2 * j + 1), 2 * e + 1))
          (fun p hp => by
            simp only [mem_filter, mem_product, mem_Icc, mem_range, key] at hp ⊢
            obtain ⟨e, he⟩ : ∃ e, p.2 = 2 * e + 1 := ⟨p.2 / 2, by omega⟩
            rw [he] at hp ⊢
            have : (2 * e + 1) * j = 2 * (e * j) + j := by ring
            have : (e + 1) * (2 * j + 1) = 2 * (e * j) + e + 2 * j + 1 := by ring
            rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), show (2 * e + 1) / 2 = e by omega]; omega)
          (fun e he => by
            simp only [mem_filter, mem_product, mem_Icc, mem_range, key] at he ⊢
            rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega)] at he
            have : (e + 1) * (2 * j + 1) = 2 * (e * j) + e + 2 * j + 1 := by ring
            have : e * (2 * j + 1) = 2 * (e * j) + e := by ring
            have : (2 * e + 1) * j = 2 * (e * j) + j := by ring
            exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩)
          (fun ⟨a, d⟩ hp => by
            simp only [mem_filter, key] at hp; obtain ⟨e, rfl⟩ : ∃ e, d = 2 * e + 1 := ⟨d / 2, by omega⟩
            have : e * (2 * j + 1) = 2 * (e * j) + e := by ring
            have : (2 * e + 1) * j = 2 * (e * j) + j := by ring
            rw [show (2 * e + 1) / 2 = e by omega]; ext <;> simp only; omega) fun _ _ => by simp; omega
      rw [hcard, F2, hdiv, if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one r)), hden,
        show (j + 1) * (2 * r + 1) + 2 * (j + 1) * (j + 1) - 3 * (j + 1) = (2 * (j + 1)) * (r + j) by
          rw [show (j + 1) * (2 * r + 1) + 2 * (j + 1) * (j + 1) = (2 * (j + 1)) * (r + j) + 3 * (j + 1) by ring, Nat.add_sub_cancel],
        Nat.mul_div_mul_left _ _ (by omega)]
  · refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun p hp => hd ?_)
    simp only [mem_filter] at hp
    have e1 : 2 * (2 * (j + 1)) * p.1 + p.2 * (2 * (j + 1)) * (2 * (j + 1) - 1) = 2 * ((j + 1) * (2 * p.1 + p.2 * (2 * j + 1))) := by
      rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]; ring
    rw [e1] at hp; exact ⟨_, (Nat.mul_left_cancel (by norm_num) hp.2).symm⟩

private lemma floor_nat (x y : ℕ) : Int.floor ((x : ℚ) / y) = ((x / y : ℕ) : ℤ) := by
  rw [Rat.floor_natCast_div_natCast]; exact (Int.natCast_div x y).symm

end OMA.P049982

open Finset OMA.S_oeis_a049982 OMA.P049982 in
theorem OMA.solution : type_of% @OMA.S_oeis_a049982.main := fun n hn => by
  have ha : a n = ∑ k ∈ Icc 2 (2 * n), (G n k).card := by
    let T : Finset (ℕ × ℕ × ℕ) := (Icc 1 n ×ˢ (Icc 1 n ×ˢ Icc 2 (2 * n))).filter fun t =>
      2 * t.2.2 * t.1 + t.2.1 * t.2.2 * (t.2.2 - 1) = 2 * n
    have hS : {t : ℕ × ℕ × ℕ | 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 2 ≤ t.2.2 ∧
        2 * t.2.2 * t.1 + t.2.1 * t.2.2 * (t.2.2 - 1) = 2 * n} = ↑T := by
      ext ⟨x, d, k⟩; simp only [Set.mem_ofPred_eq, T, coe_filter, mem_product, mem_Icc]
      refine ⟨fun ⟨h1, h2, h3, h4⟩ => ?_, fun ⟨⟨⟨h1, _⟩, ⟨h2, _⟩, ⟨h3, _⟩⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
      have := Nat.mul_le_mul (Nat.mul_le_mul_left d h3) (show 1 ≤ k - 1 by omega)
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h3) (le_refl x)
      have := Nat.mul_le_mul_left (2 * k) h1
      exact ⟨⟨⟨h1, by omega⟩, ⟨h2, by omega⟩, ⟨h3, by omega⟩⟩, h4⟩
    rw [a, hS, Set.ncard_coe_finset, ← card_sigma]
    exact card_bij' (fun t _ => ⟨t.2.2, (t.1, t.2.1)⟩) (fun s _ => (s.2.1, s.2.2, s.1))
      (fun ⟨x, d, k⟩ ht => by simp only [T, mem_filter, mem_product, mem_Icc, mem_sigma] at ht ⊢; exact ⟨ht.1.2.2, ⟨ht.1.1, ht.1.2.1⟩, ht.2⟩)
      (fun ⟨k, x, d⟩ hs => by simp only [T, mem_filter, mem_product, mem_Icc, mem_sigma] at hs ⊢; exact ⟨⟨hs.2.1.1, hs.2.1.2, hs.1⟩, hs.2.2⟩)
      (fun _ _ => rfl) fun _ _ => rfl
  have hf1 (m) (hm : m ∈ n.divisors.filter fun m => Odd m ∧ 1 < m) :
      Int.floor ((2 * ((n : ℚ) - m)) / (m * (m - 1))) = ((2 * (n - m) / (m * (m - 1)) : ℕ) : ℤ) := by
    simp only [mem_filter, Nat.mem_divisors] at hm
    have hle : m ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hm.1.2) hm.1.1
    rw [show (2 * ((n : ℚ) - m)) = ((2 * (n - m) : ℕ) : ℚ) by push_cast [hle]; ring,
      show ((m : ℚ) * (m - 1)) = ((m * (m - 1) : ℕ) : ℚ) by push_cast [show 1 ≤ m by omega]; ring, floor_nat]
  have hf2 (m) (hm : m ∈ n.divisors) :
      Int.floor (((n : ℚ) - m * (5 - (-1 : ℚ) ^ (n / m)) / 2 + m ^ 2 * (1 - (-1 : ℚ) ^ (n / m))) /
        (2 * m * (2 * m - 1))) = (F2 n m : ℤ) := by
    obtain ⟨⟨q, hq⟩, hn0⟩ := Nat.mem_divisors.mp hm
    have hm1 : 1 ≤ m := by rcases Nat.eq_zero_or_pos m with rfl | h0; simp at hq; omega; exact h0
    have hq1 : 1 ≤ q := by rcases Nat.eq_zero_or_pos q with rfl | h0; simp at hq; omega; exact h0
    have hdiv : n / m = q := by rw [hq]; exact Nat.mul_div_cancel_left q (by omega)
    rw [hdiv, F2, hdiv, show (2 * (m : ℚ) * (2 * m - 1)) = ((2 * m * (2 * m - 1) : ℕ) : ℚ) by push_cast [show 1 ≤ 2 * m by omega]; ring]
    rcases Nat.even_or_odd q with he | ho
    · have h2 : 2 * m ≤ n := by
        obtain ⟨r, rfl⟩ := he
        have : 1 ≤ r := by omega
        rw [hq]; nlinarith
      rw [if_pos he, he.neg_one_pow,
        show ((n : ℚ) - m * (5 - 1) / 2 + m ^ 2 * (1 - 1)) = ((n - 2 * m : ℕ) : ℚ) by push_cast [h2]; ring, floor_nat]
    · have h2 : 3 * m ≤ n + 2 * m * m := by rw [hq]; nlinarith
      rw [if_neg (Nat.not_even_iff_odd.2 ho), ho.neg_one_pow,
        show ((n : ℚ) - m * (5 - -1) / 2 + m ^ 2 * (1 - -1)) = ((n + 2 * m * m - 3 * m : ℕ) : ℚ) by push_cast [h2]; ring, floor_nat]
  rw [ha]; push_cast
  rw [← sum_filter_add_sum_filter_not (Icc 2 (2 * n)) Odd, sum_congr rfl hf1, sum_congr rfl hf2]
  congr 1
  · rw [sum_congr rfl fun k hk => by simp only [mem_filter, mem_Icc] at hk; rw [odd_k hk.2 hk.1.1 hn]]
    push_cast; rw [← sum_filter, filter_filter]
    refine sum_congr (by
      ext k; simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      exact ⟨fun ⟨⟨h1, _⟩, h3, h4⟩ => ⟨⟨h4, by omega⟩, h3, by omega⟩,
        fun ⟨⟨h4, _⟩, h3, h1⟩ => by have := Nat.le_of_dvd (by omega) h4; exact ⟨⟨by omega, by omega⟩, h3, h4⟩⟩)
      fun _ _ => rfl
  · have himg : (Icc 2 (2 * n)).filter (fun k => ¬ Odd k) = (Icc 1 n).image (2 * ·) := by
      ext k; simp only [mem_filter, mem_Icc, mem_image, Nat.not_odd_iff_even]
      exact ⟨fun ⟨⟨h1, h2⟩, ⟨m, hm⟩⟩ => ⟨m, ⟨by omega, by omega⟩, by omega⟩,
        fun ⟨m, ⟨h1, h2⟩, hm⟩ => ⟨⟨by omega, by omega⟩, ⟨m, by omega⟩⟩⟩
    rw [himg, sum_image fun _ _ _ _ h => by simpa using h,
      sum_congr rfl fun m hm => by simp only [mem_Icc] at hm; rw [even_k hm.1 hn]]
    push_cast; rw [← sum_filter]
    refine sum_congr (by
      ext m; simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      exact ⟨fun ⟨_, h3⟩ => ⟨h3, by omega⟩, fun ⟨h3, _⟩ => by
        have := Nat.le_of_dvd (by omega) h3; have := Nat.pos_of_dvd_of_pos h3 (by omega)
        exact ⟨⟨by omega, by omega⟩, h3⟩⟩)
      fun _ _ => rfl

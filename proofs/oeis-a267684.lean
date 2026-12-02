import OMAStatements.S_oeis_a267684

open OMA.S_oeis_a267684 PowerSeries

namespace OMA.P267684

def blocks (w : List Bool) : ℕ → List Bool → List Bool
  | 0, tail => tail | k + 1, tail => w ++ blocks w k tail

lemma blocks_append (w : List Bool) (k : ℕ) (u v : List Bool) :
    blocks w k u ++ v = blocks w k (u ++ v) := by
  induction k with | zero => rfl | succ k ih => simp only [blocks, List.append_assoc, ih]

def word0 (k : ℕ) : List Bool := blocks [true, true] k ([true, true, false, true, true] ++ blocks [true, true] k [])
def word1 (k : ℕ) : List Bool := blocks [true, true] k ([true, true, true, false, true, true, true] ++ blocks [true, true] k [])

lemma scanBlock1 (k : ℕ) (tail : List Bool) :
    scan true true (blocks [true, true] k tail) = blocks [true, true] k (scan true true tail) := by
  induction k with | zero => rfl | succ k ih => exact congrArg ([true, true] ++ ·) ih

lemma align1 (k : ℕ) (tail : List Bool) :
    blocks [true, true] (k + 2) tail = [true, true] ++ blocks [true, true] k ([true, true] ++ tail) := by
  induction k with | zero => rfl | succ k ih => exact congrArg ([true, true] ++ ·) ih

lemma cycle (k : ℕ) :
    (row (2 * k + 2) = word0 k ∧ background (2 * k + 2) = true) ∧
    (row (2 * k + 3) = word1 k ∧ background (2 * k + 3) = true) := by
  have phase0 (k : ℕ) : scan true true (word0 k ++ [true, true]) = word1 k := by
    rcases k with _ | _ | k
    · rfl
    · rfl
    · simp only [word0, word1, blocks_append, List.cons_append, List.nil_append]
      change scan true true (blocks [true, true] (k + 2) ([true, true, false, true, true] ++ blocks [true, true] (k + 2) [true, true])) =
        blocks [true, true] (k + 2) ([true, true, true, false, true, true, true] ++ blocks [true, true] (k + 2) [])
      conv_lhs => rw [align1]; rw [show ∀ t, blocks [true, true] (k + 2) t = [true, true, true, true] ++ blocks [true, true] k t from fun _ => rfl]
      conv_rhs => rw [align1, align1]
      simp only [List.cons_append, List.nil_append, scan, scanBlock1] <;> rfl
  have phase1 (k : ℕ) : scan true true (word1 k ++ [true, true]) = word0 (k + 1) := by
    rcases k with _ | k
    · rfl
    · simp only [word1, word0, blocks_append, List.cons_append, List.nil_append]
      change scan true true (blocks [true, true] (k + 1) ([true, true, true, false, true, true, true] ++ blocks [true, true] (k + 1) [true, true])) =
        blocks [true, true] (k + 2) ([true, true, false, true, true] ++ blocks [true, true] (k + 2) [])
      conv_lhs => rw [blocks, blocks]
      conv_rhs => rw [align1, align1]
      simp only [List.cons_append, List.nil_append, scan, scanBlock1] <;> rfl
  induction k with
  | zero => decide
  | succ k ih =>
    have h0 : row (2 * (k + 1) + 2) = word0 (k + 1) ∧ background (2 * (k + 1) + 2) = true := by
      rw [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by omega]
      exact ⟨by rw [row, ih.2.1, ih.2.2]; exact phase1 k, by rw [background, ih.2.2]; rfl⟩
    exact ⟨h0, by rw [show 2 * (k + 1) + 3 = (2 * (k + 1) + 2) + 1 by omega]; exact ⟨by rw [row, h0.1, h0.2]; exact phase0 (k + 1), by rw [background, h0.2]; rfl⟩⟩

lemma claim3 : ∀ n : ℕ, 1 < n → (a n : ℚ) = (10 * 100 ^ n - 9 * 10 ^ n - 1) / 9 := by
  let mag (w : List Bool) : ℚ := (10 : ℚ) ^ w.length
  let enc (w : List Bool) : ℚ := (Nat.ofDigits 10 (w.map Bool.toNat).reverse : ℕ)
  have hm_app (u v : List Bool) : mag (u ++ v) = mag u * mag v := by simp [mag, pow_add]
  have he_app (u v : List Bool) : enc (u ++ v) = enc u * mag v + enc v := by simp [enc, mag, Nat.ofDigits_append]; ring
  have run11 (k : ℕ) (tail : List Bool) :
      mag (blocks [true, true] k tail) = (100 : ℚ) ^ k * mag tail ∧
      enc (blocks [true, true] k tail) = (1 / 9) * ((100 : ℚ) ^ k - 1) * mag tail + enc tail := by
    induction k with
    | zero => simp [blocks]
    | succ k ih =>
      rw [blocks, hm_app, he_app, ih.1, ih.2, pow_succ, show mag [true, true] = 100 by decide, show enc [true, true] = 11 by decide]
      constructor <;> ring
  intro n hn
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 2 ∨ n = 2 * k + 3 := ⟨(n - 2) / 2, by omega⟩
  · change enc (row (2 * k + 2)) = _; rw [(cycle k).1.1, word0]
    simp only [he_app, hm_app, (run11 k _).1, (run11 k _).2, show enc [] = 0 by decide, show mag [] = 1 by decide,
      show enc [true, true, false, true, true] = 11011 by decide, show mag [true, true, false, true, true] = 100000 by decide]
    rw [show (100 : ℚ) ^ (2 * k + 2) = (100 : ℚ) ^ k * (100 : ℚ) ^ k * 10000 by rw [pow_add, two_mul, pow_add]; norm_num,
      show (10 : ℚ) ^ (2 * k + 2) = (100 : ℚ) ^ k * 100 by rw [pow_add, pow_mul]; norm_num]; ring
  · change enc (row (2 * k + 3)) = _; rw [(cycle k).2.1, word1]
    simp only [he_app, hm_app, (run11 k _).1, (run11 k _).2, show enc [] = 0 by decide, show mag [] = 1 by decide,
      show enc [true, true, true, false, true, true, true] = 1110111 by decide, show mag [true, true, true, false, true, true, true] = 10000000 by decide]
    rw [show (100 : ℚ) ^ (2 * k + 3) = (100 : ℚ) ^ k * (100 : ℚ) ^ k * 1000000 by rw [pow_add, two_mul, pow_add]; norm_num,
      show (10 : ℚ) ^ (2 * k + 3) = (100 : ℚ) ^ k * 1000 by rw [pow_add, pow_mul]; norm_num]; ring

end OMA.P267684

open OMA.S_oeis_a267684 OMA.P267684 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267684.main := by
  have hrec : ∀ n : ℕ, 4 < n → (a n : ℚ) = 111 * (a (n - 1) : ℚ) - 1110 * (a (n - 2) : ℚ) + 1000 * (a (n - 3) : ℚ) := fun n hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    rw [show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega, show k + 5 - 3 = k + 2 by omega,
      claim3 (k + 5) (by omega), claim3 (k + 4) (by omega), claim3 (k + 3) (by omega), claim3 (k + 2) (by omega)]
    simp only [pow_add]; ring
  refine ⟨fun n hn => by exact_mod_cast hrec n hn, ?_, claim3⟩
  let s := mk fun n => (a n : ℚ)
  change s * _ = _
  have hd : s * ((1 - X) * (1 - 10 * X) * (1 - 100 * X)) =
      C (1 : ℚ) * (s * X ^ 0) + C (-111 : ℚ) * (s * X ^ 1) + C (1110 : ℚ) * (s * X ^ 2) + C (-1000 : ℚ) * (s * X ^ 3) := by
    norm_num [map_ofNat] <;> ring
  have hn : (1 - 11 * X + 1021 * X ^ 2 - 2110 * X ^ 3 + 1000 * X ^ 4 : PowerSeries ℚ) =
      C (1 : ℚ) * X ^ 0 + C (-11 : ℚ) * X ^ 1 + C (1021 : ℚ) * X ^ 2 + C (-2110 : ℚ) * X ^ 3 + C (1000 : ℚ) * X ^ 4 := by
    norm_num [map_ofNat] <;> ring
  rw [hd, hn]
  ext n; simp only [map_add, coeff_C_mul]; simp only [coeff_X_pow, coeff_mul_X_pow', s, coeff_mk]
  by_cases h : n ≤ 4
  · have i0 : a 0 = 1 := rfl; have i1 : a 1 = 100 := rfl; have i2 : a 2 = 11011 := rfl
    have i3 : a 3 = 1110111 := rfl; have i4 : a 4 = 111101111 := rfl
    interval_cases n <;> norm_num [i0, i1, i2, i3, i4]
  · have hr := hrec n (by omega)
    simp only [if_pos (show 3 ≤ n by omega), if_pos (show 2 ≤ n by omega), if_pos (show 1 ≤ n by omega),
      if_pos (show 0 ≤ n by omega), if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 0 by omega),
      if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 4 by omega), Nat.sub_zero]
    linarith

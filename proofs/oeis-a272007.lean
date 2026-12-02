import OMAStatements.S_oeis_a272007
import Mathlib

namespace CAOEISA272007Aux
open OMA.S_oeis_a272007

def pat (b : Bool) (L : List (ℤ × ℤ)) : ℤ → ℤ → Bool := fun i j => if (i, j) ∈ L then !b else b
def inBox (L : List (ℤ × ℤ)) : Prop := ∀ p ∈ L, -2 ≤ p.1 ∧ p.1 ≤ 2 ∧ -2 ≤ p.2 ∧ p.2 ≤ 2
def nxt (code : ℕ) (g : ℤ → ℤ → Bool) : ℤ → ℤ → Bool := fun i j =>
  code.testBit ((g i j).toNat + 2 * ((g (i + 1) j).toNat + (g (i - 1) j).toNat +
    (g i (j + 1)).toNat + (g i (j - 1)).toNat))

lemma cell_succ (code t : ℕ) : cell code (t + 1) = nxt code (cell code t) := rfl
lemma cell_zero (code : ℕ) : cell code 0 = pat false [(0, 0)] := by
  funext i j; simp only [cell, pat, List.mem_singleton, Prod.mk.injEq]; by_cases h : i = 0 ∧ j = 0 <;> simp [h]

lemma step_pat (code : ℕ) (b b' : Bool) (L L' : List (ℤ × ℤ)) (hL : inBox L) (hL' : inBox L')
    (hr : code.testBit (b.toNat + 2 * (b.toNat + b.toNat + b.toNat + b.toNat)) = b')
    (hbox : ∀ x ∈ ([-3, -2, -1, 0, 1, 2, 3] : List ℤ), ∀ y ∈ ([-3, -2, -1, 0, 1, 2, 3] : List ℤ),
      nxt code (pat b L) x y = pat b' L' x y) : nxt code (pat b L) = pat b' L' := by
  have far {b : Bool} {L : List (ℤ × ℤ)} (hL : inBox L) {u v : ℤ} (h : ¬(-2 ≤ u ∧ u ≤ 2 ∧ -2 ≤ v ∧ v ≤ 2)) :
      pat b L u v = b := by simp [pat, show (u, v) ∉ L from fun hm => h (hL _ hm)]
  funext x y
  by_cases h : (-3 ≤ x ∧ x ≤ 3) ∧ (-3 ≤ y ∧ y ≤ 3)
  · exact hbox x (by simp; omega) y (by simp; omega)
  · rw [far hL' (by omega)]; unfold nxt
    rw [far hL (by omega), far hL (by omega), far hL (by omega), far hL (by omega), far hL (by omega)]; exact hr

lemma count_mem (t : ℕ) (L : List (ℤ × ℤ)) (hn : L.Nodup)
    (hb : ∀ p ∈ L, -(t : ℤ) ≤ p.1 ∧ p.1 ≤ t ∧ -(t : ℤ) ≤ p.2 ∧ p.2 ≤ t) :
    ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
      (if (((i : ℤ) - t, (j : ℤ) - t) ∈ L) then 1 else 0) = L.length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨hp, hn'⟩ := List.nodup_cons.mp hn
    have he (i j : ℕ) : (if (((i : ℤ) - t, (j : ℤ) - t) ∈ p :: L) then 1 else 0) =
        (if (((i : ℤ) - t, (j : ℤ) - t) = p) then 1 else 0) + (if (((i : ℤ) - t, (j : ℤ) - t) ∈ L) then 1 else 0) := by
      by_cases h1 : ((i : ℤ) - t, (j : ℤ) - t) = p <;> simp [List.mem_cons, h1, hp]
    simp only [he, Finset.sum_add_distrib]
    have h1 : ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
        (if (((i : ℤ) - t, (j : ℤ) - t) = p) then 1 else 0) = 1 := by
      have hp' := hb p List.mem_cons_self
      rw [Finset.sum_eq_single (p.1 + t).toNat]
      · rw [Finset.sum_eq_single (p.2 + t).toNat]
        · rw [if_pos]; ext <;> simp [Int.toNat_of_nonneg (by omega : 0 ≤ p.1 + t), Int.toNat_of_nonneg (by omega : 0 ≤ p.2 + t)]
        · intro j _ hj; rw [if_neg]; intro e; apply hj; have := congrArg Prod.snd e; dsimp at this; omega
        · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ => if_neg fun e => hi (by have := congrArg Prod.fst e; dsimp at this; omega)
      · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
    rw [h1, ih hn' (fun q hq => hb q (List.mem_cons_of_mem _ hq))]; simp [add_comm]

lemma onCount_false (code t : ℕ) (L : List (ℤ × ℤ)) (hn : L.Nodup)
    (hb : ∀ p ∈ L, -(t : ℤ) ≤ p.1 ∧ p.1 ≤ t ∧ -(t : ℤ) ≤ p.2 ∧ p.2 ≤ t)
    (h : cell code t = pat false L) : onCount code t = L.length := by
  unfold onCount; rw [h, ← count_mem t L hn hb]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    unfold pat; by_cases hm : ((i : ℤ) - t, (j : ℤ) - t) ∈ L <;> simp [hm]

lemma onCount_true (code t : ℕ) (L : List (ℤ × ℤ)) (hn : L.Nodup)
    (hb : ∀ p ∈ L, -(t : ℤ) ≤ p.1 ∧ p.1 ≤ t ∧ -(t : ℤ) ≤ p.2 ∧ p.2 ≤ t)
    (h : cell code t = pat true L) : onCount code t + L.length = (2 * t + 1) ^ 2 := by
  unfold onCount; rw [h, ← count_mem t L hn hb, ← Finset.sum_add_distrib]
  have e (i : ℕ) : (∑ j ∈ Finset.range (2 * t + 1), (if pat true L ((i : ℤ) - t) ((j : ℤ) - t) = true then 1 else 0) +
      ∑ j ∈ Finset.range (2 * t + 1), (if (((i : ℤ) - t, (j : ℤ) - t) ∈ L) then 1 else 0)) = 2 * t + 1 := by
    rw [← Finset.sum_add_distrib]
    trans ∑ _j ∈ Finset.range (2 * t + 1), 1
    · exact Finset.sum_congr rfl fun j _ => by unfold pat; by_cases hm : ((i : ℤ) - t, (j : ℤ) - t) ∈ L <;> simp [hm]
    · simp
  simp only [e, Finset.sum_const, Finset.card_range, smul_eq_mul, sq]

def L1 : List (ℤ × ℤ) := [(0, 0)]
def L5 : List (ℤ × ℤ) := [(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)]
lemma hL1 : inBox L1 := by unfold inBox L1; decide
lemma hL5 : inBox L5 := by unfold inBox L5; decide

lemma st1 : cell 413 1 = pat true L1 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, cell_succ, cell_zero]
  exact step_pat 413 false true L1 L1 hL1 hL1 (by decide) (by decide)

lemma stP (m : ℕ) : cell 413 (2 + 2 * m) = pat false L5 ∧ cell 413 (2 + 2 * m + 1) = pat true L1 := by
  have sBA := step_pat 413 true false L1 L5 hL1 hL5 (by decide) (by decide)
  have sAB := step_pat 413 false true L5 L1 hL5 hL1 (by decide) (by decide)
  induction m with
  | zero =>
    have h2 : cell 413 2 = pat false L5 := by rw [show (2 : ℕ) = 1 + 1 from rfl, cell_succ, st1]; exact sBA
    exact ⟨h2, by rw [show 2 + 2 * 0 + 1 = 2 + 1 from rfl, cell_succ, h2]; exact sAB⟩
  | succ k ih =>
    have h1 : cell 413 (2 + 2 * (k + 1)) = pat false L5 := by
      rw [show 2 + 2 * (k + 1) = 2 + 2 * k + 1 + 1 by ring, cell_succ, ih.2]; exact sBA
    exact ⟨h1, by rw [cell_succ, h1]; exact sAB⟩

lemma a_eq (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℚ) = (5 / 2 + 2 * n + 2 * (n : ℚ) ^ 2) + (-1 : ℚ) ^ n * (5 / 2 - 2 * n - 2 * (n : ℚ) ^ 2) := by
  unfold a
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 + 2 * m ∨ n = 2 + 2 * m + 1 := ⟨(n - 2) / 2, by omega⟩
  · have h := onCount_false 413 (2 + 2 * m) L5 (by decide) (fun p hp => by have := hL5 p hp; omega) (stP m).1
    rw [h, Even.neg_one_pow ⟨1 + m, by ring⟩]; simp only [L5, List.length_cons, List.length_nil]; norm_num
  · have h := onCount_true 413 (2 + 2 * m + 1) L1 (by decide) (fun p hp => by have := hL1 p hp; omega) (stP m).2
    have h' : (onCount 413 (2 + 2 * m + 1) : ℚ) + 1 = (2 * (2 + 2 * (m : ℚ) + 1) + 1) ^ 2 := by
      simp [L1] at h; exact_mod_cast h
    rw [Odd.neg_one_pow ⟨1 + m, by ring⟩]; push_cast; linarith

end CAOEISA272007Aux

open OMA.S_oeis_a272007 CAOEISA272007Aux PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a272007.main := by
  have av0 : (a 0 : ℚ) = 1 := by
    have h := onCount_false 413 0 L1 (by decide) (by decide) (cell_zero 413)
    unfold a; rw [h]; norm_num [L1]
  have av1 : (a 1 : ℚ) = 8 := by
    have h := onCount_true 413 1 L1 (by decide) (by decide) st1
    unfold a; simp [L1] at h; exact_mod_cast (by omega : onCount 413 1 = 8)
  have avn (k : ℕ) (hk : 2 ≤ k) := a_eq k hk
  refine ⟨fun n hn => ?_, ?_⟩
  · rcases Nat.lt_or_ge n 8 with h | h
    · interval_cases n; have := avn 3 (by omega); have := avn 5 (by omega); have := avn 7 (by omega); norm_num at *; linarith
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      rw [show m + 8 - 2 = m + 6 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 6 = m + 2 by omega,
        a_eq (m + 8) (by omega), a_eq (m + 6) (by omega), a_eq (m + 4) (by omega), a_eq (m + 2) (by omega)]
      push_cast; ring
  · have coeff_term (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
        coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
      rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']; split_ifs <;> simp [coeff_mk]
    rw [show (((X - 1) ^ 3 * (X + 1) ^ 3) : PowerSeries ℚ) =
        C (-1) * X ^ 0 + C 3 * X ^ 2 + C (-3) * X ^ 4 + C 1 * X ^ 6 by simp only [map_one, map_ofNat, map_neg]; ring,
      show ((-4 * X ^ 6 + 7 * X ^ 4 - 24 * X ^ 3 - 2 * X ^ 2 - 8 * X - 1) : PowerSeries ℚ) =
        C (-1) * X ^ 0 + C (-8) * X ^ 1 + C (-2) * X ^ 2 + C (-24) * X ^ 3 + C 7 * X ^ 4 + C (-4) * X ^ 6 by
        simp only [map_one, map_ofNat, map_neg]; ring]
    ext n; simp only [mul_add, map_add, coeff_term, coeff_C_mul_X_pow]
    rcases Nat.lt_or_ge n 8 with h | h
    · have av2 : (a 2 : ℚ) = 5 := by rw [a_eq 2 (by omega)]; norm_num
      have av3 : (a 3 : ℚ) = 48 := by rw [a_eq 3 (by omega)]; norm_num
      have av4 : (a 4 : ℚ) = 5 := by rw [a_eq 4 (by omega)]; norm_num
      have av5 : (a 5 : ℚ) = 120 := by rw [a_eq 5 (by omega)]; norm_num
      have av6 : (a 6 : ℚ) = 5 := by rw [a_eq 6 (by omega)]; norm_num
      have av7 : (a 7 : ℚ) = 224 := by rw [a_eq 7 (by omega)]; norm_num
      interval_cases n <;> norm_num [av0, av1, av2, av3, av4, av5, av6, av7]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      simp only [show 0 ≤ m + 8 by omega, show 2 ≤ m + 8 by omega, show 4 ≤ m + 8 by omega, show 6 ≤ m + 8 by omega,
        show m + 8 ≠ 0 by omega, show m + 8 ≠ 1 by omega, show m + 8 ≠ 2 by omega, show m + 8 ≠ 3 by omega,
        show m + 8 ≠ 4 by omega, show m + 8 ≠ 6 by omega, ↓reduceIte,
        show m + 8 - 0 = m + 8 by omega, show m + 8 - 2 = m + 6 by omega,
        show m + 8 - 4 = m + 4 by omega, show m + 8 - 6 = m + 2 by omega,
        a_eq (m + 8) (by omega), a_eq (m + 6) (by omega), a_eq (m + 4) (by omega), a_eq (m + 2) (by omega)]
      push_cast; ring

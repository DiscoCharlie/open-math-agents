import OMAStatements.S_oeis_a273335
import Mathlib

namespace CAOEISA273335Aux
open OMA.S_oeis_a273335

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
      by_cases h1 : ((i : ℤ) - t, (j : ℤ) - t) = p
      · simp [h1, hp]
      · simp [List.mem_cons, h1]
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
def L8 : List (ℤ × ℤ) := [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)]

lemma inBox_L1 : inBox L1 := by unfold inBox L1; decide
lemma inBox_L5 : inBox L5 := by unfold inBox L5; decide
lemma inBox_L8 : inBox L8 := by unfold inBox L8; decide

lemma fam_cell (code : ℕ) (hc : code = 657 ∨ code = 665) :
    cell code 1 = pat true L5 ∧ cell code 2 = pat true L8 ∧ ∀ t, 3 ≤ t → cell code t = pat true L1 := by
  have h1 : cell code 1 = pat true L5 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, cell_succ, cell_zero]
    rcases hc with rfl | rfl <;> exact step_pat _ false true L1 L5 inBox_L1 inBox_L5 (by decide) (by decide)
  have h2 : cell code 2 = pat true L8 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, cell_succ, h1]
    rcases hc with rfl | rfl <;> exact step_pat _ true true L5 L8 inBox_L5 inBox_L8 (by decide) (by decide)
  refine ⟨h1, h2, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base =>
    rw [show (3 : ℕ) = 2 + 1 from rfl, cell_succ, h2]
    rcases hc with rfl | rfl <;> exact step_pat _ true true L8 L1 inBox_L8 inBox_L1 (by decide) (by decide)
  | succ k _ ih =>
    rw [cell_succ, ih]
    rcases hc with rfl | rfl <;> exact step_pat _ true true L1 L1 inBox_L1 inBox_L1 (by decide) (by decide)

lemma a_closed (n : ℕ) (hn : 1 < n) : (a n : ℤ) = 2 ^ (n + 2) * (2 ^ n - 1) := by
  have hge4 : 4 ≤ 2 ^ n := (by norm_num : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by norm_num) hn
  have hcnt := onCount_true 657 (2 ^ n - 1) L1 (by decide) (fun p hp => by have := inBox_L1 p hp; omega)
    ((fam_cell 657 (Or.inl rfl)).2.2 (2 ^ n - 1) (by omega))
  have hcast : ((a n : ℕ) : ℤ) + 1 = (2 * ((2 ^ n - 1 : ℕ) : ℤ) + 1) ^ 2 := by unfold a aOf; exact_mod_cast hcnt
  rw [Nat.cast_sub (Nat.one_le_pow n 2 (by norm_num))] at hcast; push_cast at hcast
  rw [pow_add]; norm_num; linarith

lemma a_rec (n : ℕ) (hn : 3 < n) : (a n : ℤ) = 6 * (a (n - 1) : ℤ) - 8 * (a (n - 2) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
    a_closed (m + 4) (by omega), a_closed (m + 3) (by omega), a_closed (m + 2) (by omega)]
  simp only [pow_add]; ring

lemma a0_val : a 0 = 1 := by decide
lemma a1_val : a 1 = 4 := by
  have := onCount_true 657 1 L5 (by decide) (by decide) (fam_cell 657 (Or.inl rfl)).1
  unfold a aOf; simp [L5] at this; omega

open PowerSeries in
lemma a_gf : A = (1 - 2 * X + 32 * X ^ 2 - 32 * X ^ 3) * ((1 - 2 * X) * (1 - 4 * X))⁻¹ := by
  have hden : constantCoeff (((1 - 2 * X) * (1 - 4 * X)) : ℚ⟦X⟧) ≠ 0 := by simp
  have ha2 : a 2 = 48 := by have h := a_closed 2 (by omega); rw [show (2 : ℤ) ^ (2 + 2) * (2 ^ 2 - 1) = 48 by norm_num] at h; omega
  have ha3 : a 3 = 224 := by have h := a_closed 3 (by omega); rw [show (2 : ℤ) ^ (3 + 2) * (2 ^ 3 - 1) = 224 by norm_num] at h; omega
  have eQ : A * ((1 - 2 * X) * (1 - 4 * X)) =
      C (1 : ℚ) * A + C (-6 : ℚ) * (A * X ^ 1) + C (8 : ℚ) * (A * X ^ 2) := by
    simp only [map_neg, map_ofNat, map_one]; ring
  have eP : (1 - 2 * X + 32 * X ^ 2 - 32 * X ^ 3 : ℚ⟦X⟧) =
      C (1 : ℚ) + C (-2 : ℚ) * X ^ 1 + C (32 : ℚ) * X ^ 2 + C (-32 : ℚ) * X ^ 3 := by
    simp only [map_neg, map_ofNat, map_one]; ring
  have key : A * ((1 - 2 * X) * (1 - 4 * X)) = 1 - 2 * X + 32 * X ^ 2 - 32 * X ^ 3 := by
    rw [eQ, eP]; ext n; simp only [map_add, coeff_C_mul, coeff_mul_X_pow', A, coeff_mk, coeff_C]
    rcases Nat.lt_or_ge n 4 with hn | hn
    · interval_cases n <;> norm_num [a0_val, a1_val, ha2, ha3]
    · simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
        show n ≠ 0 by omega, show n - 1 ≠ 0 by omega, show n - 2 ≠ 0 by omega, show n - 3 ≠ 0 by omega, ↓reduceIte]
      have hr : (a n : ℚ) = 6 * (a (n - 1) : ℚ) - 8 * (a (n - 2) : ℚ) := by exact_mod_cast a_rec n hn
      linarith
  rw [← key, mul_assoc, PowerSeries.mul_inv_cancel _ hden, mul_one]

end CAOEISA273335Aux

open OMA.S_oeis_a273335 CAOEISA273335Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a273335.main := by
  have h657 := fam_cell 657 (Or.inl rfl)
  have h665 := fam_cell 665 (Or.inr rfl)
  refine ⟨fun n => by
    unfold a aOf onCount; congr 1
    rcases Nat.lt_or_ge (2 ^ n - 1) 3 with hlt | hge
    · interval_cases (2 ^ n - 1)
      · rw [cell_zero, cell_zero]
      · rw [h665.1, h657.1]
      · rw [h665.2.1, h657.2.1]
    · rw [h665.2.2 _ hge, h657.2.2 _ hge],
    fun n => by
      have r261 : ∀ m, cell 261 (2 * m) = pat false L1 ∧ cell 261 (2 * m + 1) = pat true L1 := fun m => by
        have s01 := step_pat 261 false true L1 L1 inBox_L1 inBox_L1 (by decide) (by decide)
        have s10 := step_pat 261 true false L1 L1 inBox_L1 inBox_L1 (by decide) (by decide)
        induction m with
        | zero => exact ⟨cell_zero 261, by rw [show 2 * 0 + 1 = 0 + 1 from rfl, cell_succ, cell_zero]; exact s01⟩
        | succ k ih =>
          have h1 : cell 261 (2 * (k + 1)) = pat false L1 := by rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, cell_succ, ih.2]; exact s10
          exact ⟨h1, by rw [cell_succ, h1]; exact s01⟩
      rcases n with _ | _ | k
      · have h261 : aOf 261 0 = 1 := by decide
        simp [a0_val, h261]
      · have h261 : aOf 261 1 = 8 := by
          have := onCount_true 261 1 L1 (by decide) (by decide) (r261 0).2; unfold aOf; simp [L1] at this; omega
        simp [a1_val, h261]
      · have hge4 : 4 ≤ 2 ^ (k + 2) := (by norm_num : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
        have hev : 2 ^ (k + 2) % 2 = 0 := by rw [pow_succ]; omega
        have hm : 2 ^ (k + 2) - 1 = 2 * ((2 ^ (k + 2) - 2) / 2) + 1 := by omega
        have heq : a (k + 2) = aOf 261 (k + 2) := by
          unfold a aOf onCount; rw [h657.2.2 _ (by omega), hm, (r261 _).2]
        simp [heq],
    a_closed, a_rec, a_gf⟩

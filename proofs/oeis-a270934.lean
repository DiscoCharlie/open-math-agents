import OMAStatements.S_oeis_a270934
import Mathlib

namespace OMA.P_a270934
open OMA.S_oeis_a270934 PowerSeries

def step (g : ℤ → ℤ → Bool) : ℤ → ℤ → Bool := fun i j =>
  (221 : ℕ).testBit ((g i j).toNat + 2 * ((g (i + 1) j).toNat + (g (i - 1) j).toNat + (g i (j + 1)).toNat + (g i (j - 1)).toNat))

def pat (s : Bool) (L : List (ℤ × ℤ)) : ℤ → ℤ → Bool := fun x y => if (x, y) ∈ L then !s else s
def inBox (L : List (ℤ × ℤ)) : Prop := ∀ p ∈ L, -2 ≤ p.1 ∧ p.1 ≤ 2 ∧ -2 ≤ p.2 ∧ p.2 ≤ 2

lemma step_pat (s s' : Bool) (L L' : List (ℤ × ℤ)) (hL : inBox L) (hL' : inBox L')
    (hr : (221 : ℕ).testBit (s.toNat + 2 * (s.toNat + s.toNat + s.toNat + s.toNat)) = s')
    (hbox : ∀ x ∈ ([-3, -2, -1, 0, 1, 2, 3] : List ℤ), ∀ y ∈ ([-3, -2, -1, 0, 1, 2, 3] : List ℤ),
      step (pat s L) x y = pat s' L' x y) : step (pat s L) = pat s' L' := by
  have far {b : Bool} {M : List (ℤ × ℤ)} (hM : inBox M) {u v : ℤ} (h : ¬(-2 ≤ u ∧ u ≤ 2 ∧ -2 ≤ v ∧ v ≤ 2)) :
      pat b M u v = b := by simp [pat, show (u, v) ∉ M from fun hm => h (hM _ hm)]
  funext x y
  by_cases h : (-3 ≤ x ∧ x ≤ 3) ∧ (-3 ≤ y ∧ y ≤ 3)
  · exact hbox x (by simp; omega) y (by simp; omega)
  · rw [far hL' (by omega)]; unfold step
    rw [far hL (by omega), far hL (by omega), far hL (by omega), far hL (by omega), far hL (by omega)]; exact hr

lemma memCount_eq (t : ℕ) (ht : 2 ≤ t) (L : List (ℤ × ℤ)) (hnd : L.Nodup) (hin : inBox L) :
    (∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
      if (((i : ℤ) - t, (j : ℤ) - t) ∈ L) then (1 : ℤ) else 0) = L.length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨hp, hnd'⟩ := List.nodup_cons.1 hnd
    have hpb := hin p List.mem_cons_self
    have key (i j : ℕ) : (if (((i : ℤ) - t, (j : ℤ) - t) ∈ p :: L) then (1 : ℤ) else 0) =
        (if (((i : ℤ) - t, (j : ℤ) - t) = p) then 1 else 0) + (if (((i : ℤ) - t, (j : ℤ) - t) ∈ L) then 1 else 0) := by
      by_cases h1 : ((i : ℤ) - t, (j : ℤ) - t) = p
      · simp [h1, hp]
      · simp [h1]
    simp only [key, Finset.sum_add_distrib]
    have hs : (∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
        if (((i : ℤ) - t, (j : ℤ) - t) = p) then (1 : ℤ) else 0) = 1 := by
      obtain ⟨a, b⟩ := p; dsimp at hpb
      have h1 : ∀ i ∈ Finset.range (2 * t + 1), (∑ j ∈ Finset.range (2 * t + 1),
          if (((i : ℤ) - t, (j : ℤ) - t) = (a, b)) then (1 : ℤ) else 0) = if i = (a + t).toNat then 1 else 0 := fun i _ => by
        simp only [show ∀ j : ℕ, (((i : ℤ) - t, (j : ℤ) - t) = (a, b)) ↔ j = (b + t).toNat ∧ i = (a + t).toNat by
          intro j; simp only [Prod.mk.injEq]; omega]
        by_cases hi : i = (a + t).toNat <;> simp [hi, show (b + t).toNat < 2 * t + 1 by omega]
      rw [Finset.sum_congr rfl h1]; simp [show (a + t).toNat < 2 * t + 1 by omega]
    rw [hs, ih hnd' (fun q hq => hin q (List.mem_cons_of_mem _ hq))]; simp; ring

lemma count_pat (s : Bool) (t : ℕ) (ht : 2 ≤ t) (L : List (ℤ × ℤ)) (hnd : L.Nodup) (hin : inBox L)
    (h : cell 221 t = pat s L) :
    ((onCount 221 t : ℕ) : ℤ) = if s then (2 * (t : ℤ) + 1) ^ 2 - L.length else (L.length : ℤ) := by
  unfold onCount; rw [h, ← memCount_eq t ht L hnd hin]; push_cast
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, pat]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : ((i : ℤ) - t, (j : ℤ) - t) ∈ L <;> simp [h1]
  · simp only [↓reduceIte]
    have key (i j : ℕ) : (if pat true L ((i : ℤ) - t) ((j : ℤ) - t) = true then (1 : ℤ) else 0) =
        1 - if (((i : ℤ) - t, (j : ℤ) - t) ∈ L) then 1 else 0 := by
      unfold pat; by_cases h1 : ((i : ℤ) - t, (j : ℤ) - t) ∈ L <;> simp [h1]
    simp only [key, Finset.sum_sub_distrib]; simp; ring

abbrev L2 : List (ℤ × ℤ) := [(-1, 0), (0, -1), (0, 1), (1, 0)]
abbrev L3 : List (ℤ × ℤ) := [(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)]
abbrev L4 : List (ℤ × ℤ) := [(-2, 0), (-1, 0), (0, -2), (0, -1), (0, 0), (0, 1), (0, 2), (1, 0), (2, 0)]

lemma cell_succ (t : ℕ) : cell 221 (t + 1) = step (cell 221 t) := funext fun _ => funext fun _ => rfl

lemma s2 : cell 221 2 = pat false L2 := by
  have s0 : cell 221 0 = pat false [(0, 0)] := funext fun i => funext fun j => by
    rw [cell]; unfold pat; by_cases h : i = 0 ∧ j = 0 <;> simp [h]
  have s1 : cell 221 1 = pat true [(0, 0)] := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, cell_succ, s0]
    exact step_pat false true _ _ (by unfold inBox; decide) (by unfold inBox; decide) (by decide) (by decide)
  rw [show (2 : ℕ) = 1 + 1 from rfl, cell_succ, s1]
  exact step_pat true false _ _ (by unfold inBox; decide) (by unfold inBox; decide) (by decide) (by decide)

lemma sper (k : ℕ) : cell 221 (2 * k + 3) = pat true L3 ∧ cell 221 (2 * k + 4) = pat false L4 := by
  have h34 (t : ℕ) (ht : cell 221 t = pat true L3) : cell 221 (t + 1) = pat false L4 := by
    rw [cell_succ, ht]; exact step_pat true false _ _ (by unfold inBox; decide) (by unfold inBox; decide) (by decide) (by decide)
  induction k with
  | zero =>
    have s3 : cell 221 3 = pat true L3 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, cell_succ, s2]
      exact step_pat false true _ _ (by unfold inBox; decide) (by unfold inBox; decide) (by decide) (by decide)
    exact ⟨s3, h34 3 s3⟩
  | succ k ih =>
    have h1 : cell 221 (2 * (k + 1) + 3) = pat true L3 := by
      rw [show 2 * (k + 1) + 3 = (2 * k + 4) + 1 by omega, cell_succ, ih.2]
      exact step_pat false true _ _ (by unfold inBox; decide) (by unfold inBox; decide) (by decide) (by decide)
    exact ⟨h1, h34 _ h1⟩

lemma a_cl (n : ℕ) (hn : 3 ≤ n) :
    (a n : ℚ) = (5 + 13 * (-1 : ℚ) ^ n - 4 * (-1 + (-1 : ℚ) ^ n) * n - 4 * (-1 + (-1 : ℚ) ^ n) * (n : ℚ) ^ 2) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · have h := count_pat true (2 * k + 3) (by omega) L3 (by decide) (by unfold inBox; decide) (sper k).1
    have h' : (a (2 * k + 3) : ℚ) = (2 * ((2 * k + 3 : ℕ) : ℚ) + 1) ^ 2 - 5 := by
      unfold a; exact_mod_cast (by simpa using h : ((onCount 221 (2 * k + 3) : ℕ) : ℤ) = (2 * ((2 * k + 3 : ℕ) : ℤ) + 1) ^ 2 - 5)
    rw [h', show (-1 : ℚ) ^ (2 * k + 3) = -1 by rw [pow_add, pow_mul]; norm_num]; push_cast; ring
  · rw [show 2 * k + 1 + 3 = 2 * k + 4 by omega]
    have h := count_pat false (2 * k + 4) (by omega) L4 (by decide) (by unfold inBox; decide) (sper k).2
    have h' : (a (2 * k + 4) : ℚ) = 9 := by unfold a; exact_mod_cast (by simpa using h : ((onCount 221 (2 * k + 4) : ℕ) : ℤ) = 9)
    rw [h', show (-1 : ℚ) ^ (2 * k + 4) = 1 by rw [pow_add, pow_mul]; norm_num]; push_cast; ring

end OMA.P_a270934

set_option maxHeartbeats 1600000 in
open OMA.S_oeis_a270934 OMA.P_a270934 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a270934.main := by
  refine ⟨fun n hn => (a_cl n hn).trans (by ring),
    fun n hn hp => (a_cl n (by omega)).trans (by rw [hp.neg_one_pow]; ring),
    fun n hn hp => (a_cl n (by omega)).trans (by rw [hp.neg_one_pow]; ring),
    fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    simp only [show m + 9 - 2 = m + 7 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 6 = m + 3 by omega]
    rw [a_cl (m + 9) (by omega), a_cl (m + 7) (by omega), a_cl (m + 5) (by omega), a_cl (m + 3) (by omega)]
    push_cast; ring
  · have ct (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) : coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
      rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']; split_ifs <;> simp [coeff_mk]
    have hD : ((1 - X) ^ 3 * (1 + X) ^ 3 : PowerSeries ℚ) = C 1 * X ^ 0 + C (-3) * X ^ 2 + C 3 * X ^ 4 + C (-1) * X ^ 6 := by
      simp only [map_one, map_ofNat, map_neg]; ring
    have hN : (1 + 8 * X + X ^ 2 + 20 * X ^ 3 + 8 * X ^ 5 - 7 * X ^ 6 - 4 * X ^ 7 + 5 * X ^ 8 : PowerSeries ℚ) =
        C 1 * X ^ 0 + C 8 * X ^ 1 + C 1 * X ^ 2 + C 20 * X ^ 3 + C 8 * X ^ 5 + C (-7) * X ^ 6 + C (-4) * X ^ 7 + C 5 * X ^ 8 := by
      simp only [map_one, map_ofNat, map_neg]; ring
    have a0 : (a 0 : ℚ) = 1 := by unfold a; rw [show onCount 221 0 = 1 by decide]; norm_num
    have a1 : (a 1 : ℚ) = 8 := by unfold a; rw [show onCount 221 1 = 8 by decide]; norm_num
    have a2 : (a 2 : ℚ) = 4 := by
      unfold a; exact_mod_cast (by simpa using count_pat false 2 le_rfl L2 (by decide) (by unfold inBox; decide) s2 : ((onCount 221 2 : ℕ) : ℤ) = 4)
    rw [hD, hN]; ext n
    simp only [mul_add, map_add, ct, coeff_C_mul_X_pow]
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | n
    · simp [a0]
    · simp [a1]
    · simp [a0, a2]; norm_num
    · simp [a1, a_cl 3 (by omega)]; norm_num
    · simp [a0, a2, a_cl 4 (by omega)]; norm_num
    · simp [a1, a_cl 3 (by omega), a_cl 5 (by omega)]; norm_num
    · simp [a0, a2, a_cl 4 (by omega), a_cl 6 (by omega)]; norm_num
    · simp [a1, a_cl 3 (by omega), a_cl 5 (by omega), a_cl 7 (by omega)]; norm_num
    · simp [a2, a_cl 4 (by omega), a_cl 6 (by omega), a_cl 8 (by omega)]; norm_num
    · simp [a_cl (n + 9) (by omega), a_cl (n + 7) (by omega), a_cl (n + 5) (by omega), a_cl (n + 3) (by omega)]; ring

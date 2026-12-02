import OMAStatements.S_oeis_a153010
import Mathlib

namespace OMA.P_a153010
open OMA.S_oeis_a153010 PowerSeries

noncomputable def φ (K : ℕ) : PowerSeries ℚ :=
  (1 + X) * (1 - X)⁻¹ * ∏ k ∈ Finset.Icc 1 K, (1 + X ^ (2 ^ k - 1) + 2 * X ^ (2 ^ k))

lemma coeff_φ_succ (K m : ℕ) : coeff m (φ (K + 1)) =
    coeff m (φ K) + (if 2 ^ (K + 1) - 1 ≤ m then coeff (m - (2 ^ (K + 1) - 1)) (φ K) else 0) +
      2 * (if 2 ^ (K + 1) ≤ m then coeff (m - 2 ^ (K + 1)) (φ K) else 0) := by
  have h1 : φ (K + 1) = φ K + X ^ (2 ^ (K + 1) - 1) * φ K + C (2 : ℚ) * (X ^ (2 ^ (K + 1)) * φ K) := by
    unfold φ; rw [Finset.prod_Icc_succ_top (by omega), map_ofNat]; ring
  rw [h1, map_add, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul']

lemma coeff_φ_zero (m : ℕ) : coeff m (φ 0) = if m = 0 then 1 else 2 := by
  have hinv : (1 - X : PowerSeries ℚ)⁻¹ = mk 1 :=
    ((eq_inv_iff_mul_eq_one (by simp)).mpr (mk_one_mul_one_sub_eq_one ℚ)).symm
  have h : φ 0 = mk 1 + X * mk 1 := by unfold φ; rw [hinv]; simp; ring
  rw [h, map_add]; rcases m with _ | m
  · simp
  · rw [coeff_succ_X_mul]; simp; norm_num

lemma coeff_φ_top : ∀ K m, 2 ^ (K + 1) - 1 ≤ m → coeff m (φ K) = 2 * 4 ^ K
  | 0, m, h => by rw [coeff_φ_zero, if_neg (by omega)]; norm_num
  | K + 1, m, h => by
    have : 2 ^ (K + 1 + 1) = 2 * 2 ^ (K + 1) := by ring
    have : 1 ≤ 2 ^ (K + 1) := Nat.one_le_two_pow
    rw [coeff_φ_succ, if_pos (by omega), if_pos (by omega), coeff_φ_top K m (by omega),
      coeff_φ_top K _ (by omega), coeff_φ_top K _ (by omega)]; ring

lemma coeff_φ_stab (K m : ℕ) (hm : m < 2 ^ (K + 1) - 1) : ∀ j, coeff m (φ (K + j)) = coeff m (φ K)
  | 0 => rfl
  | j + 1 => by
    have : 2 ^ (K + 1) ≤ 2 ^ (K + j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [← add_assoc, coeff_φ_succ, if_neg (by omega), if_neg (by omega), coeff_φ_stab K m hm j]; ring

noncomputable def av (m : ℕ) : ℚ := coeff m (φ m)

lemma coeff_φ_eq (K m : ℕ) (hm : m < 2 ^ (K + 1) - 1) : coeff m (φ K) = av m := by
  unfold av; rcases le_total K m with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h; exact (coeff_φ_stab K (K + j) hm j).symm
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact coeff_φ_stab m m (by have : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self; omega) j

lemma b_succ (n : ℕ) : A153006 (n + 1) = av n := by
  have : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
  have : 2 ^ (n + 1) ≤ 2 ^ (n + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [A153006, show toothpickGF (n + 1) = X * φ (n + 1) by unfold toothpickGF φ; ring,
    coeff_succ_X_mul, coeff_φ_eq _ _ (by omega)]

def InZ (n : ℕ) : Prop := n ≤ 2 ∨ ∃ j, n = 2 ^ j - 1

lemma key : ∀ K n, n < 2 ^ K → 0 ≤ A153007 n ∧ (A153007 n = 0 ↔ InZ n)
  | 0, n, h => by
    obtain rfl : n = 0 := by simpa using h
    have hb0 : A153006 0 = 0 := by simp [A153006, show toothpickGF 0 = X * φ 0 by unfold toothpickGF φ; ring]
    simp [A153007, hb0, InZ]
  | K + 1, n, h => by
    by_cases hlt : n < 2 ^ K
    · exact key K n hlt
    rcases K with _ | J
    · obtain rfl : n = 1 := by simp at h hlt; omega
      rw [A153007, show (1 : ℕ) = 0 + 1 from rfl, b_succ, av, coeff_φ_zero, if_pos rfl]
      exact ⟨by norm_num, ⟨fun _ => Or.inl (by norm_num), fun _ => by norm_num⟩⟩
    · obtain ⟨r, rfl⟩ : ∃ r, n = 2 ^ (J + 1) + r := ⟨n - 2 ^ (J + 1), by omega⟩
      have e2 : 2 ^ (J + 1 + 1) = 2 * 2 ^ (J + 1) := by ring
      have e4 : 2 ^ (J + 2) = 4 * 2 ^ J := by ring
      have e1 : 2 ^ (J + 1) = 2 * 2 ^ J := by ring
      have hp : 1 ≤ 2 ^ (J + 1) := Nat.one_le_two_pow
      have hr : r < 2 ^ (J + 1) := by omega
      have hB : av (2 ^ (J + 1) - 1 + r) = 2 * 4 ^ J + (if r < 2 ^ (J + 1) - 1 then av r else 2 * 4 ^ J) +
          2 * (if 1 ≤ r then av (r - 1) else 0) := by
        rw [← coeff_φ_eq (J + 1) _ (by omega), coeff_φ_succ, coeff_φ_top J _ (by omega), if_pos (by omega)]
        congr 1
        · congr 1; rw [show 2 ^ (J + 1) - 1 + r - (2 ^ (J + 1) - 1) = r by omega]
          split_ifs with h <;> [exact coeff_φ_eq J r h; exact coeff_φ_top J r (by omega)]
        · congr 1; by_cases h1 : 1 ≤ r
          · rw [if_pos (by omega), if_pos h1, show 2 ^ (J + 1) - 1 + r - 2 ^ (J + 1) = r - 1 by omega]
            exact coeff_φ_eq J (r - 1) (by omega)
          · rw [if_neg (by omega), if_neg h1]
      set t : ℚ := (2 : ℚ) ^ J with ht
      have ht1 : (1 : ℚ) ≤ t := one_le_pow₀ (by norm_num)
      rw [A153007, show 2 ^ (J + 1) + r = (2 ^ (J + 1) - 1 + r) + 1 by omega, b_succ, hB,
        show (((2 ^ (J + 1) - 1 + r + 1 : ℕ) : ℚ)) = 2 * t + r by
          rw [show 2 ^ (J + 1) - 1 + r + 1 = 2 ^ (J + 1) + r by omega]; push_cast; ring,
        show (4 : ℚ) ^ J = t ^ 2 by rw [ht, ← pow_mul, mul_comm, pow_mul]; norm_num]
      rcases Nat.eq_zero_or_pos r with rfl | hr1
      · rw [if_pos (by omega), if_neg (by omega), show av 0 = 1 by rw [av, coeff_φ_zero, if_pos rfl]]
        simp only [Nat.cast_zero, add_zero, mul_zero]
        rcases Nat.eq_zero_or_pos J with rfl | hJ
        · simp only [pow_zero] at ht; rw [ht]; exact ⟨by norm_num, ⟨fun _ => Or.inl (by norm_num), fun _ => by norm_num⟩⟩
        · have ht2 : (2 : ℚ) ≤ t := ht ▸ (by norm_num : (2 : ℚ) = 2 ^ 1) ▸ pow_le_pow_right₀ (by norm_num) hJ
          refine ⟨by nlinarith, ⟨fun h0 => absurd h0 (by nlinarith), fun hz => ?_⟩⟩
          have hJ2 : 2 ≤ 2 ^ J := (by norm_num : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by norm_num) hJ
          rcases hz with h | ⟨j, hj⟩
          · omega
          · rcases j with _ | j
            · simp at hj
            · have : 2 ^ (j + 1) = 2 * 2 ^ j := (by ring)
              have : 1 ≤ 2 ^ j := Nat.one_le_two_pow; omega
      · by_cases htop : r = 2 ^ (J + 1) - 1
        · rw [if_neg (by omega), if_pos (show 1 ≤ r by omega)]
          have hz : A153007 (2 ^ (J + 1) - 1) = 0 := (key (J + 1) (2 ^ (J + 1) - 1) (by omega)).2.mpr (Or.inr ⟨J + 1, rfl⟩)
          have hrm : r - 1 + 1 = 2 ^ (J + 1) - 1 := by omega
          rw [A153007, ← hrm, b_succ] at hz
          have hcr : ((r - 1 + 1 : ℕ) : ℚ) = 2 * t - 1 := by rw [hrm]; push_cast [Nat.cast_sub hp]; rw [ht]; ring
          rw [hcr] at hz; rw [show (r : ℚ) = 2 * t - 1 by rw [show r = r - 1 + 1 by omega]; exact hcr,
            show av (r - 1) = (2 * t - 1) * (2 * t - 1 + 1) / 2 by linarith]
          exact ⟨by nlinarith, ⟨fun _ => Or.inr ⟨J + 2, by omega⟩, fun _ => by ring⟩⟩
        · rw [if_pos (by omega), if_pos (show 1 ≤ r by omega)]
          have k1 := (key (J + 1) r hr).1
          have k2 := (key (J + 1) (r + 1) (by omega)).1
          rw [A153007, b_succ] at k2; rw [A153007, show r = (r - 1) + 1 by omega, b_succ] at k1
          rw [show (r - 1 + 1 : ℕ) = r by omega] at k1; push_cast at k2
          have hrq : (1 : ℚ) ≤ r := by exact_mod_cast hr1
          have hrt : (r : ℚ) ≤ 2 * t - 2 := by
            have : ((2 ^ (J + 1) - 2 : ℕ) : ℚ) = 2 * t - 2 := by
              push_cast [Nat.cast_sub (show 2 ≤ 2 ^ (J + 1) by omega)]; rw [ht]; ring
            rw [← this]; exact_mod_cast (by omega : r ≤ 2 ^ (J + 1) - 2)
          have hpos : 0 < (2 * t + r) * (2 * t + r + 1) / 2 - (2 * t ^ 2 + av r + 2 * av (r - 1)) := by
            nlinarith [mul_nonneg (sub_nonneg.mpr hrq) (sub_nonneg.mpr hrt)]
          refine ⟨hpos.le, ⟨fun h0 => absurd h0 hpos.ne', fun hz => ?_⟩⟩
          have : 2 ≤ 2 ^ (J + 1) := (by norm_num : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
          rcases hz with h | ⟨j, hj⟩
          · omega
          · have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
            have b1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (by omega : 2 ^ (J + 1) < 2 ^ j)
            have b2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (by omega : 2 ^ j < 2 ^ (J + 2))
            omega

end OMA.P_a153010

open OMA.S_oeis_a153010 OMA.P_a153010 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a153010.main := by
  let f (n : ℕ) : ℕ := if n ≤ 2 then n else 2 ^ (n - 1) - 1
  have f_mono : StrictMono f := strictMono_nat_of_lt_succ fun n => by
    dsimp only [f]; split_ifs with h1 h2
    · omega
    · obtain rfl : n = 2 := (by omega)
      norm_num
    · omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      rw [show k + 3 + 1 - 1 = k + 3 by omega, show k + 3 - 1 = k + 2 by omega]
      have : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := (by ring)
      have : 1 ≤ 2 ^ (k + 2) := Nat.one_le_two_pow; omega
  have ha : ∀ n, a n = f n := by
    have hR : Set.range f = Set.ofPred InZ := by
      ext m; simp only [Set.mem_range, Set.mem_ofPred_eq, InZ, f]
      refine ⟨fun ⟨n, hn⟩ => by subst hn; split_ifs with h; exact Or.inl h; exact Or.inr ⟨n - 1, rfl⟩, ?_⟩
      rintro (h | ⟨j, rfl⟩)
      · exact ⟨m, if_pos h⟩
      · rcases j with _ | _ | j
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · exact ⟨j + 3, by rw [if_neg (by omega), show j + 3 - 1 = j + 2 by omega]⟩
    have hinf : (Set.ofPred InZ).Infinite := hR ▸ Set.infinite_range_of_injective f_mono.injective
    have hp : (fun m => A153007 m = 0) = InZ := funext fun m => propext (key m m Nat.lt_two_pow_self).2
    have hnth : Nat.nth (fun m => A153007 m = 0) = f := by
      rw [hp]; exact (StrictMono.range_inj (Nat.nth_strictMono hinf) f_mono).mp (by rw [Nat.range_nth_of_infinite hinf, hR])
    intro n; exact congrFun hnth n
  have f_big (k : ℕ) : f (k + 3) = 2 ^ (k + 2) - 1 := by dsimp only [f]; rw [if_neg (by omega), show k + 3 - 1 = k + 2 by omega]
  have f_cast (k : ℕ) : (f (k + 3) : ℚ) = 2 ^ (k + 2) - 1 := by rw [f_big]; push_cast [Nat.cast_sub Nat.one_le_two_pow]; ring
  refine ⟨?_, fun n hn => ?_, fun n hn => ?_⟩
  · rw [show (mk fun n => (a n : ℚ)) * ((1 - X) * (1 - 2 * X)) =
        mk (fun n => (a n : ℚ)) - C (3 : ℚ) * (X ^ 1 * mk fun n => (a n : ℚ)) + C (2 : ℚ) * (X ^ 2 * mk fun n => (a n : ℚ)) by
        simp only [map_ofNat]; ring,
      show (X : PowerSeries ℚ) * (1 - X - X ^ 2 + 2 * X ^ 3) = X ^ 1 - X ^ 2 - X ^ 3 + C (2 : ℚ) * X ^ 4 by
        simp only [map_ofNat]; ring]
    ext m; simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk, ha]
    rcases m with _ | _ | _ | _ | _ | k
    · simp [f]
    · simp [f]
    · simp [f]; norm_num
    · simp [f]; norm_num
    · simp [f]; norm_num
    · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show k + 1 + 1 + 1 + 1 + 1 = (k + 2) + 3 by ring, show (k + 2) + 3 - 1 = (k + 1) + 3 by omega,
        show (k + 2) + 3 - 2 = k + 3 by omega, f_cast, f_cast, f_cast]; ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    rw [ha, ha, ha, show k + 5 - 1 = (k + 1) + 3 by omega, show k + 5 - 2 = k + 3 by omega,
      show k + 5 = (k + 2) + 3 by ring, f_big, f_big, f_big]
    push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := k + 2)), Nat.cast_sub (Nat.one_le_two_pow (n := k + 1 + 2)),
      Nat.cast_sub (Nat.one_le_two_pow (n := k + 2 + 2))]; ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [ha, f_big, show k + 3 - 1 = k + 2 by omega]

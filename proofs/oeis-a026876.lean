import OMAStatements.S_oeis_a026876
import Mathlib

namespace OMA.P_a026876
open PowerSeries OMA.S_oeis_a026876

lemma exists_quad (w : PowerSeries ℚ) (hw : constantCoeff w = 0) : ∃ g : PowerSeries ℚ, g = 1 + w * g ^ 2 := by
  have hcat : map (Nat.castRingHom ℚ) catalanSeries = 1 + X * (map (Nat.castRingHom ℚ) catalanSeries) ^ 2 := by
    have h := congrArg (map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
    simp only [map_add, map_mul, map_pow, map_one, map_X] at h; linear_combination -h
  have ha : HasSubst w := HasSubst.of_constantCoeff_zero' hw
  have h := congrArg (subst w) hcat
  rw [subst_add ha, subst_mul ha, subst_pow ha, subst_X ha, show (1 : PowerSeries ℚ).subst w = 1 by rw [← coe_substAlgHom ha, map_one]] at h
  exact ⟨_, h⟩

noncomputable def rho (A B : PowerSeries ℚ) : ℕ → PowerSeries ℚ
  | 0 => 1
  | j + 1 => rho A B j * X * if j % 2 = 0 then A else B

noncomputable def Phi (c A B E : PowerSeries ℚ) (d : ℤ) : PowerSeries ℚ :=
  if 0 ≤ d then E * rho A B d.toNat else E * (X * c) ^ (-d).toNat

lemma Phi_neg (c A B E : PowerSeries ℚ) (e : ℕ) : Phi c A B E (-(e : ℤ)) = E * (X * c) ^ e := by
  cases e with
  | zero => simp [Phi, rho]
  | succ e => simp only [Phi, if_neg (by omega : ¬(0 : ℤ) ≤ -((e + 1 : ℕ) : ℤ)), neg_neg, Int.toNat_natCast]

lemma Phi_rec (c A B E : PowerSeries ℚ) (hc : c = 1 + X ^ 2 * c ^ 2) (hA : A = 1 + X ^ 2 * A + X ^ 2 * A * B)
    (hB : B = 1 + X ^ 2 * A * B) (hE : E * (1 - X ^ 2 * A - X ^ 2 * c) = 1) (d : ℤ) :
    Phi c A B E d = (if d = 0 then 1 else 0) + X * (Phi c A B E (d - 1) + Phi c A B E (d + 1)) +
      if d % 2 = 1 ∧ 1 ≤ d then X ^ 2 * Phi c A B E d else 0 := by
  have pn (j : ℕ) : Phi c A B E j = E * rho A B j := by simp [Phi]
  obtain ⟨m, rfl | rfl⟩ := d.eq_nat_or_neg
  · cases m with
    | zero =>
      rw [show ((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) by norm_num, show ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) by norm_num,
        pn, pn, Phi_neg]; simp [rho]; linear_combination hE
    | succ i =>
      rw [show ((i + 1 : ℕ) : ℤ) - 1 = i by push_cast; ring, show ((i + 1 : ℕ) : ℤ) + 1 = ((i + 2 : ℕ) : ℤ) by push_cast; ring,
        pn, pn, pn, if_neg (by omega : ¬((i + 1 : ℕ) : ℤ) = 0)]
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · rw [if_pos (by omega : ((i + 1 : ℕ) : ℤ) % 2 = 1 ∧ 1 ≤ ((i + 1 : ℕ) : ℤ))]
        simp only [rho, h, show (i + 1) % 2 = 1 by omega, ↓reduceIte, show ¬((1 : ℕ) = 0) by decide]
        linear_combination (E * rho A B i * X) * hA
      · rw [if_neg (by omega : ¬(((i + 1 : ℕ) : ℤ) % 2 = 1 ∧ 1 ≤ ((i + 1 : ℕ) : ℤ)))]
        simp only [rho, h, show (i + 1) % 2 = 0 by omega, ↓reduceIte, show ¬((1 : ℕ) = 0) by decide]
        linear_combination (E * rho A B i * X) * hB
  · cases m with
    | zero =>
      rw [show -((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) by norm_num, show -((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) by norm_num,
        show -((0 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) by norm_num, pn, pn, Phi_neg]; simp [rho]; linear_combination hE
    | succ e =>
      rw [show -((e + 1 : ℕ) : ℤ) - 1 = -((e + 2 : ℕ) : ℤ) by push_cast; ring,
        show -((e + 1 : ℕ) : ℤ) + 1 = -((e : ℕ) : ℤ) by push_cast; ring,
        Phi_neg, Phi_neg, Phi_neg, if_neg (by omega), if_neg (by omega)]
      linear_combination (E * (X * c) ^ e * X) * hc

section Cols
variable (F : ℤ → PowerSeries ℚ)
variable (hF : ∀ d, F d = (if d = 0 then 1 else 0) + X * (F (d - 1) + F (d + 1)) +
  if d % 2 = 1 ∧ 1 ≤ d then X ^ 2 * F d else 0)
include hF

lemma co0 (d : ℤ) : coeff 0 (F d) = if d = 0 then 1 else 0 := by rw [hF d]; split_ifs <;> simp

lemma co1 (d : ℤ) : coeff 1 (F d) = (if d = 1 then 1 else 0) + if d = -1 then 1 else 0 := by
  have hi : coeff 1 ((if d % 2 = 1 ∧ 1 ≤ d then X ^ 2 * F d else 0) : PowerSeries ℚ) = 0 := by
    split_ifs
    · rw [coeff_X_pow_mul']; simp
    · simp
  have hj : coeff 1 ((if d = 0 then 1 else 0) : PowerSeries ℚ) = 0 := by split_ifs <;> simp [coeff_one]
  rw [congrArg (coeff 1) (hF d), map_add, map_add, coeff_succ_X_mul, map_add, co0 F hF, co0 F hF, hi, hj]
  simp only [show d - 1 = 0 ↔ d = 1 by omega, show d + 1 = 0 ↔ d = -1 by omega]; ring

lemma co2 (n : ℕ) (d : ℤ) : coeff (n + 2) (F d) = coeff (n + 1) (F (d - 1)) + coeff (n + 1) (F (d + 1)) +
    if d % 2 = 1 ∧ 1 ≤ d then coeff n (F d) else 0 := by
  have hi : coeff (n + 2) ((if d % 2 = 1 ∧ 1 ≤ d then X ^ 2 * F d else 0) : PowerSeries ℚ) =
      if d % 2 = 1 ∧ 1 ≤ d then coeff n (F d) else 0 := by
    split_ifs
    · rw [coeff_X_pow_mul']; simp
    · simp
  have hj : coeff (n + 2) ((if d = 0 then 1 else 0) : PowerSeries ℚ) = 0 := by split_ifs <;> simp [coeff_one]
  rw [congrArg (coeff (n + 2)) (hF d), map_add, map_add, coeff_succ_X_mul, map_add, hi, hj]; ring

lemma tri (n : ℕ) : ∀ k : ℤ, ((triangle n k : ℕ) : ℚ) = coeff n (F ((n : ℤ) - 2 * k)) := by
  induction n using Nat.twoStepInduction with
  | zero => intro k; rw [co0 F hF]; by_cases hk : k = 0 <;> simp [triangle, hk, show ¬k = 0 → ¬((0 : ℕ) : ℤ) - 2 * k = 0 by omega]
  | one =>
    intro k; rw [co1 F hF]
    by_cases hk : k = 0; · subst hk; simp [triangle]
    by_cases hk1 : k = 1; · subst hk1; simp [triangle]
    rw [if_neg (by omega), if_neg (by omega)]; simp [triangle, hk, hk1]
  | more n ih0 ih1 =>
    intro k
    rw [co2 F hF, show ((n + 2 : ℕ) : ℤ) - 2 * k - 1 = ((n + 1 : ℕ) : ℤ) - 2 * k by push_cast; ring,
      show ((n + 2 : ℕ) : ℤ) - 2 * k + 1 = ((n + 1 : ℕ) : ℤ) - 2 * (k - 1) by push_cast; ring, ← ih1 k, ← ih1 (k - 1)]
    simp only [triangle]
    by_cases h : n % 2 = 1 ∧ 2 * k ≤ ((n + 1 : ℕ) : ℤ)
    · rw [if_pos h, if_pos (by omega), show ((n + 2 : ℕ) : ℤ) - 2 * k = (n : ℤ) - 2 * (k - 1) by push_cast; ring, ← ih0 (k - 1)]; push_cast; ring
    · rw [if_neg h, if_neg (by omega)]; push_cast; ring

lemma par (n : ℕ) : ∀ d : ℤ, ((n : ℤ) - d) % 2 = 1 → coeff n (F d) = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => intro d hd; rw [co0 F hF, if_neg (by omega)]
  | one => intro d hd; rw [co1 F hF, if_neg (by omega), if_neg (by omega), add_zero]
  | more n ih0 ih1 =>
    intro d hd; rw [co2 F hF, ih1 (d - 1) (by omega), ih1 (d + 1) (by omega)]
    split_ifs
    · rw [ih0 d (by omega)]; ring
    · ring

end Cols
end OMA.P_a026876

open PowerSeries OMA.S_oeis_a026876 OMA.P_a026876 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026876.main := by
  obtain ⟨c, hc⟩ := exists_quad (X ^ 2) (by simp)
  set I : PowerSeries ℚ := (1 - X ^ 2)⁻¹
  have hI1 : (1 - X ^ 2) * I = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  obtain ⟨B, hB0⟩ := exists_quad (X ^ 2 * I) (by simp)
  set A := B * I; set E := (1 - X ^ 2 * A - X ^ 2 * c)⁻¹
  have hA : A = 1 + X ^ 2 * A + X ^ 2 * A * B := by linear_combination hB0 + B * hI1
  have hB : B = 1 + X ^ 2 * A * B := by linear_combination hB0
  have hBA : B = (1 - X ^ 2) * A := by linear_combination (-B) * hI1
  have hE : E * (1 - X ^ 2 * A - X ^ 2 * c) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
  have hF := Phi_rec c A B E hc hA hB hE
  have h2 : (2 : ℕ) ≠ 0 := by norm_num
  have hg : expand 2 h2 f = E * c := by
    ext n; obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [coeff_expand_mul, ← coeff_succ_X_mul (2 * m) (E * c)]; simp only [f, coeff_mk, a]
      rw [tri _ hF, show ((2 * m + 1 : ℕ) : ℤ) - 2 * ((m : ℤ) + 1) = -((1 : ℕ) : ℤ) by push_cast; ring, Phi_neg]; congr 1; ring
    · rw [coeff_expand_of_not_dvd 2 h2 f (by omega), ← coeff_succ_X_mul (2 * m + 1) (E * c),
        show X * (E * c) = Phi c A B E (-((1 : ℕ) : ℤ)) by rw [Phi_neg]; ring]
      exact (par _ hF _ _ (by omega)).symm
  set q : PowerSeries ℚ := X ^ 2; set g : PowerSeries ℚ := E * c
  have hR2 : (1 - q) * A = 1 + q * (1 - q) * A ^ 2 := by linear_combination hB - (1 - q * A) * hBA
  have hN : g * q * A = g * (1 - q * c) - c := by linear_combination (-c) * hE
  have hR : (1 - q) * (g * (1 - q * c) - c) * g - q * g ^ 2 - (1 - q) * (g * (1 - q * c) - c) ^ 2 = 0 := by
    rw [← hN]; linear_combination (q * g ^ 2) * hR2
  have hlin : (-g ^ 2 * q ^ 3 - 2 * g * q ^ 2 + 2 * g * q - q + 1) + ((q - 1) * (g * q + 1)) * c = 0 := by
    linear_combination q * hR + ((q - 1) * (g * q + 1) ^ 2) * hc
  have hqP : q * (q ^ 6 * g ^ 4 + q ^ 3 * (4 * q - 1) * (q - 1) * g ^ 3 + q * (q - 1) * (6 * q ^ 2 - 6 * q + 1) * g ^ 2 +
      (4 * q - 1) * (q - 1) ^ 2 * g + (q - 1) ^ 2) = 0 := by
    linear_combination (q * (-g ^ 2 * q ^ 3 - 2 * g * q ^ 2 + 2 * g * q - q + 1) + (q - 1) * (g * q + 1) -
      q * ((q - 1) * (g * q + 1)) * c) * hlin - ((q - 1) * (g * q + 1)) ^ 2 * hc
  have hP := (mul_eq_zero.1 hqP).resolve_left (pow_ne_zero 2 X_ne_zero)
  have hexp : expand 2 h2 (X ^ 6 * f ^ 4 + X ^ 3 * (4 * X - 1) * (X - 1) * f ^ 3 + X * (X - 1) * (6 * X ^ 2 - 6 * X + 1) * f ^ 2 +
      (4 * X - 1) * (X - 1) ^ 2 * f + (X - 1) ^ 2) = 0 := by
    simp only [map_add, map_mul, map_pow, map_sub, map_one, map_ofNat, expand_X, hg]; linear_combination hP
  ext n; have h := congrArg (coeff (2 * n)) hexp; rw [coeff_expand_mul] at h; simpa using h

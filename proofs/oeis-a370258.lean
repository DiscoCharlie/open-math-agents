import OMAStatements.S_oeis_a370258
import Mathlib

namespace OMA.P370258
open Polynomial Nat Finset

private noncomputable def ca : Polynomial ℚ := 1 + 3 * X
private noncomputable def cb : Polynomial ℚ := 2 * X + 3 * X ^ 2
private noncomputable def cc : Polynomial ℚ := X ^ 2 + X ^ 3
private noncomputable def Phi : Polynomial (Polynomial ℚ) := 1 + C ca * X + C cb * X ^ 2 + C cc * X ^ 3
private noncomputable def dPhi : Polynomial (Polynomial ℚ) := C ca + C (2 * cb) * X + C (3 * cc) * X ^ 2

private lemma d_Phi : derivative Phi = dPhi := by
  rw [Phi, dPhi]
  simp only [map_add, map_mul, derivative_one, derivative_C, derivative_X, derivative_X_pow, derivative_mul, map_ofNat]
  push_cast
  rw [show (C (2 : Polynomial ℚ)) = 2 from map_ofNat _ 2, show (C (3 : Polynomial ℚ)) = 3 from map_ofNat _ 3]
  ring

private noncomputable def Y (s : ℕ) (q : Polynomial (Polynomial ℚ)) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun m => (q * Phi ^ (m + s)).coeff m

private lemma Y_add (s : ℕ) (q r) : Y s (q + r) = Y s q + Y s r := by ext m; simp [Y, add_mul]
private lemma Y_C (s : ℕ) (a q) : Y s (C a * q) = PowerSeries.C a * Y s q := by
  ext m; simp [Y, mul_assoc, coeff_C_mul, PowerSeries.coeff_C_mul]
private lemma Y_X (s : ℕ) (q) : Y s (X * q) = PowerSeries.X * Y (s + 1) q := by
  ext m; rcases m with _ | k
  · simp [Y, mul_assoc]
  · rw [PowerSeries.coeff_succ_X_mul]; simp only [Y, PowerSeries.coeff_mk, mul_assoc, coeff_X_mul]
    rw [show k + 1 + s = k + (s + 1) by ring]

private def IsRec (F : ℕ → PowerSeries (Polynomial ℚ)) : Prop :=
  ∀ s, F (s + 1) = F s + PowerSeries.X * (PowerSeries.C ca * F (s + 1) +
    PowerSeries.X * (PowerSeries.C cb * F (s + 2) + PowerSeries.X * (PowerSeries.C cc * F (s + 3))))

private lemma Y_rec (q) : IsRec fun s => Y s q := fun s => by
  have h1 : Y s (Phi * q) = Y (s + 1) q := by
    ext m; simp only [Y, PowerSeries.coeff_mk]; rw [show q * Phi ^ (m + (s + 1)) = Phi * q * Phi ^ (m + s) by ring]
  rw [show Phi * q = q + C ca * (X * q) + C cb * (X * (X * q)) + C cc * (X * (X * (X * q))) by rw [Phi]; ring,
    Y_add, Y_add, Y_add, Y_C, Y_C, Y_C, Y_X, Y_X, Y_X, Y_X, Y_X, Y_X] at h1
  linear_combination -h1

private lemma rec_uniq {F G} (hF : IsRec F) (hG : IsRec G) (h0 : F 0 = G 0) (s : ℕ) : F s = G s := by
  have cXm (n : ℕ) (f : PowerSeries (Polynomial ℚ)) :
      PowerSeries.coeff n (PowerSeries.X * f) = if n = 0 then 0 else PowerSeries.coeff (n - 1) f := by
    rcases n with _ | n <;> simp [PowerSeries.coeff_succ_X_mul]
  have key : ∀ m s, PowerSeries.coeff m (F s) = PowerSeries.coeff m (G s) := fun m => by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro s; induction s with
      | zero => rw [h0]
      | succ s ihs =>
        rw [hF, hG]; simp only [map_add, cXm, PowerSeries.coeff_C_mul]; rw [ihs]
        split_ifs
        all_goals try rw [ih (m - 1) (by omega)]
        all_goals try rw [ih (m - 1 - 1) (by omega)]
        all_goals try rw [ih (m - 1 - 1 - 1) (by omega)]
        all_goals rfl
  exact PowerSeries.ext fun m => key m s

private noncomputable def Qs (s : ℕ) : PowerSeries (Polynomial ℚ) := Y s 1 - PowerSeries.X * Y s dPhi

private lemma Qs_zero : Qs 0 = 1 := PowerSeries.ext fun m => by
  rcases m with _ | k
  · simp [Qs, Y]
  · rw [Qs, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, if_neg (succ_ne_zero k)]
    simp only [Y, PowerSeries.coeff_mk, one_mul, add_zero]
    have hd := coeff_derivative (Phi ^ (k + 1)) k
    rw [derivative_pow_succ, d_Phi, mul_assoc, coeff_C_mul] at hd
    refine sub_eq_zero.mpr (mul_left_cancel₀ (cast_add_one_ne_zero k : ((k : Polynomial ℚ) + 1) ≠ 0) ?_)
    rw [mul_comm dPhi (Phi ^ k)]; linear_combination -hd

private lemma th_B : PowerSeries.X * PowerSeries.derivative (Polynomial ℚ) (Qs 1) = (Y 0 1 - 1) * Qs 1 := by
  have hQ : IsRec Qs := fun s => by simp only [Qs]; linear_combination Y_rec 1 s - PowerSeries.X * Y_rec dPhi s
  have hQp : ∀ n, Qs n = Qs 1 ^ n := by
    have hs := rec_uniq (F := fun n => Qs (n + 1)) (G := fun n => Qs 1 * Qs n) (fun s => hQ (s + 1))
      (fun s => by linear_combination Qs 1 * hQ s) (by simp [Qs_zero])
    intro n; induction n with | zero => simp [Qs_zero] | succ n ih => rw [hs, ih, pow_succ, mul_comm]
  have hB : Qs 1 = 1 + PowerSeries.X * (PowerSeries.C ca * Qs 1 +
      PowerSeries.X * (PowerSeries.C cb * Qs 1 ^ 2 + PowerSeries.X * (PowerSeries.C cc * Qs 1 ^ 3))) := by
    have h := hQ 0; simp only [zero_add] at h; rw [Qs_zero, hQp 2, hQp 3] at h; exact h
  have hY (s : ℕ) : Y s 1 = Y 0 1 * Qs 1 ^ s := by
    rw [rec_uniq (F := fun s => Y s 1) (G := fun s => Y 0 1 * Qs s) (Y_rec 1)
      (fun s => by linear_combination Y 0 1 * hQ s) (by simp [Qs_zero]) s, hQp]
  have hYd : Y 0 dPhi = PowerSeries.C ca * Y 0 1 + PowerSeries.C (2 * cb) * (PowerSeries.X * Y 1 1) +
      PowerSeries.C (3 * cc) * (PowerSeries.X * (PowerSeries.X * Y 2 1)) := by
    rw [show dPhi = C ca * 1 + C (2 * cb) * (X * 1) + C (3 * cc) * (X * (X * 1)) by rw [dPhi]; ring,
      Y_add, Y_add, Y_C, Y_C, Y_C, Y_X, Y_X, Y_X]
  have hG : Y 0 1 * (1 - PowerSeries.X * (PowerSeries.C ca + 2 * PowerSeries.C cb * PowerSeries.X * Qs 1 +
      3 * PowerSeries.C cc * PowerSeries.X ^ 2 * Qs 1 ^ 2)) = 1 := by
    have h := Qs_zero; rw [Qs, hYd, hY 1, hY 2] at h
    rw [show PowerSeries.C (2 * cb) = 2 * (PowerSeries.C cb : PowerSeries (Polynomial ℚ)) by rw [map_mul, map_ofNat],
      show PowerSeries.C (3 * cc) = 3 * (PowerSeries.C cc : PowerSeries (Polynomial ℚ)) by rw [map_mul, map_ofNat]] at h
    linear_combination h
  let th (f : PowerSeries (Polynomial ℚ)) := PowerSeries.X * PowerSeries.derivative (Polynomial ℚ) f
  have thm (f g) : th (f * g) = th f * g + f * th g := by simp only [th, Derivation.leibniz, smul_eq_mul]; ring
  have tha (f g) : th (f + g) = th f + th g := by simp only [th, map_add]; ring
  have h1 : th (Qs 1) = (PowerSeries.C ca + 2 * PowerSeries.C cb * PowerSeries.X * Qs 1 +
      3 * PowerSeries.C cc * PowerSeries.X ^ 2 * Qs 1 ^ 2) * (PowerSeries.X * Qs 1 + PowerSeries.X * th (Qs 1)) := by
    conv_lhs => rw [hB]
    have th2 : th (Qs 1 ^ 2) = 2 * Qs 1 * th (Qs 1) := by rw [sq, thm]; ring
    have th3 : th (Qs 1 ^ 3) = 3 * Qs 1 ^ 2 * th (Qs 1) := by rw [show Qs 1 ^ 3 = Qs 1 ^ 2 * Qs 1 by ring, thm, th2]; ring
    simp only [tha, thm, th2, th3, show th 1 = 0 by simp [th], show th PowerSeries.X = PowerSeries.X by simp [th],
      show ∀ a, th (PowerSeries.C a) = 0 by intro; simp [th]]; ring
  change th (Qs 1) = (Y 0 1 - 1) * Qs 1
  linear_combination Y 0 1 * h1 - th (Qs 1) * hG - Qs 1 * hG

private lemma Phi_pow_coeff (N m : ℕ) : (Phi ^ N).coeff m =
    ∑ i ∈ range (N + 1), ((N.choose i : ℕ) : Polynomial ℚ) *
      (if i ≤ m then C (((3 * N - i).choose (m - i) : ℕ) : ℚ) * X ^ (m - i) else 0) := by
  have hL : ∀ M j, ((1 + C X * X : Polynomial (Polynomial ℚ)) ^ M).coeff j = C ((M.choose j : ℕ) : ℚ) * X ^ j := fun M => by
    induction M with
    | zero => intro j; rcases j with _ | j <;> simp [coeff_one]
    | succ M ih =>
      intro j
      rw [pow_succ, show ((1 + C X * X : Polynomial (Polynomial ℚ)) ^ M) * (1 + C X * X) =
        (1 + C X * X) ^ M + C X * (X * (1 + C X * X) ^ M) by ring]
      rcases j with _ | j
      · rw [coeff_add, coeff_C_mul, coeff_X_mul_zero, ih]; simp
      · rw [coeff_add, coeff_C_mul, coeff_X_mul, ih, ih, choose_succ_succ']; push_cast; simp only [map_add]; ring
  rw [show Phi = (X + (1 + C X * X)) * (1 + C X * X) ^ 2 by
      simp only [Phi, ca, cb, cc, map_add, map_mul, map_pow, map_one, map_ofNat]; ring,
    mul_pow, add_pow, sum_mul, finsetSum_coeff]
  refine sum_congr rfl fun i hi => ?_
  have hiN : i ≤ N := by rw [mem_range] at hi; omega
  have hp : (1 + C X * X : Polynomial (Polynomial ℚ)) ^ (N - i) * ((1 + C X * X) ^ 2) ^ N = (1 + C X * X) ^ (3 * N - i) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [show (X : Polynomial (Polynomial ℚ)) ^ i * (1 + C X * X) ^ (N - i) * ((N.choose i : ℕ) : Polynomial (Polynomial ℚ)) *
      ((1 + C X * X) ^ 2) ^ N = C ((N.choose i : ℕ) : Polynomial ℚ) * (X ^ i * ((1 + C X * X) ^ (N - i) * ((1 + C X * X) ^ 2) ^ N)) by
      rw [C_eq_natCast]; ring, hp, coeff_C_mul, coeff_X_pow_mul']
  split_ifs with h
  · rw [hL]
  · rfl

private lemma coeff_Bser (m : ℕ) : PowerSeries.coeff m (Qs 1) = OMA.S_oeis_a370258.B m := by
  refine mul_left_cancel₀ (cast_add_one_ne_zero m : ((m : Polynomial ℚ) + 1) ≠ 0) ?_
  have hBm : (Phi ^ (m + 1)).coeff m = ((m : Polynomial ℚ) + 1) * OMA.S_oeis_a370258.B m := by
    have hB : OMA.S_oeis_a370258.B m = ∑ k ∈ Icc 1 (m + 1), C (OMA.S_oeis_a370258.T102537 (m + 1) k) * X ^ (k - 1) := by
      rcases m with _ | m
      · simp [OMA.S_oeis_a370258.B, OMA.S_oeis_a370258.T102537]
      · rw [OMA.S_oeis_a370258.B, if_neg (succ_ne_zero m)]
    rw [hB, mul_sum, Phi_pow_coeff, sum_range_succ, if_neg (by omega : ¬ m + 1 ≤ m), mul_zero, add_zero]
    refine sum_nbij' (fun x => m + 1 - x) (fun x => m + 1 - x)
      (fun a ha => by simp only [mem_range, mem_Icc] at ha ⊢; omega)
      (fun a ha => by simp only [mem_range, mem_Icc] at ha ⊢; omega)
      (fun a ha => by simp only [mem_range] at ha; omega)
      (fun a ha => by simp only [mem_Icc] at ha; omega) fun a ha => ?_
    simp only [mem_range] at ha
    have hcan (x : ℚ) : ((m : Polynomial ℚ) + 1) * C (x / ((m + 1 : ℕ) : ℚ)) = C x := by
      rw [show ((m : Polynomial ℚ) + 1) = C ((m : ℚ) + 1) by simp, ← map_mul]; congr 1
      have : ((m : ℚ) + 1) ≠ 0 := cast_add_one_ne_zero m; push_cast; field_simp
    rw [if_pos (by omega : a ≤ m), OMA.S_oeis_a370258.T102537, ← mul_assoc ((m : Polynomial ℚ) + 1), hcan,
      choose_symm (by omega : a ≤ m + 1), show 2 * (m + 1) + (m + 1 - a) = 3 * (m + 1) - a by omega,
      show m + 1 - a - 1 = m - a by omega]
    simp only [cast_mul, map_mul, map_natCast]; ring
  rw [← hBm]
  rcases m with _ | k
  · simp [Qs, Y]
  · rw [Qs, map_sub, PowerSeries.coeff_succ_X_mul]; simp only [Y, PowerSeries.coeff_mk, one_mul]
    have hd := coeff_derivative (Phi ^ (k + 1 + 1)) k
    rw [derivative_pow_succ, d_Phi, mul_assoc, coeff_C_mul] at hd
    rw [show k + 1 + 1 = k + (1 + 1) by ring] at hd ⊢; rw [mul_comm dPhi]; push_cast at hd ⊢; linear_combination -hd

end OMA.P370258

open Polynomial Finset OMA.P370258 in
theorem OMA.solution : type_of% @OMA.S_oeis_a370258.main := fun n _ => by
  have hR (k : ℕ) : PowerSeries.coeff (k + 1) (Y 0 1 - 1) = OMA.S_oeis_a370258.R (k + 1) := by
    rw [map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k), sub_zero]
    simp only [Y, PowerSeries.coeff_mk, one_mul, add_zero, Phi_pow_coeff, OMA.S_oeis_a370258.R]
    refine sum_nbij' (fun x => k + 1 - x) (fun x => k + 1 - x)
      (fun a ha => by simp only [mem_range] at ha ⊢; omega) (fun a ha => by simp only [mem_range] at ha ⊢; omega)
      (fun a ha => by simp only [mem_range] at ha; omega) (fun a ha => by simp only [mem_range] at ha; omega) fun a ha => ?_
    simp only [mem_range] at ha; have h1 : a ≤ k + 1 := by omega
    rw [if_pos h1, Nat.choose_symm h1, show 2 * (k + 1) + (k + 1 - a) = 3 * (k + 1) - a by omega]
    simp only [Nat.cast_mul, map_mul, map_natCast]; ring
  have h := congrArg (PowerSeries.coeff n) th_B
  have hth : PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative (Polynomial ℚ) (Qs 1)) =
      (n : Polynomial ℚ) * PowerSeries.coeff n (Qs 1) := by
    rcases n with _ | k
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring
  rw [hth, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ'] at h
  simp only [coeff_Bser, hR, show PowerSeries.coeff 0 (Y 0 1 - 1) = 0 by simp [Y], zero_mul, add_zero] at h
  have hIcc (f : ℕ → Polynomial ℚ) : ∀ m, ∑ k ∈ Icc 1 m, f k = ∑ k ∈ range m, f (k + 1) := fun m => by
    induction m with | zero => simp | succ m ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]
  rw [h, hIcc]

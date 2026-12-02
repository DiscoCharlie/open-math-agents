import OMAStatements.S_oeis_a396806
import Mathlib

namespace OMA.P_a396806
open OMA.S_oeis_a396806 PowerSeries Finset

def egf (f : ℕ → ℤ) : PowerSeries ℚ := mk fun n => (f n : ℚ) / n.factorial

def hdivpow (g : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, n => if n = 0 then 1 else 0
  | _ + 1, 0 => 0
  | k + 1, n + 1 => ∑ j ∈ range (n + 1), (Nat.choose n j : ℤ) * g (j + 1) * hdivpow g k (n - j)

def hcomp (f g : ℕ → ℤ) (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), f k * hdivpow g k n

lemma egf_inj {f g : ℕ → ℤ} (h : egf f = egf g) : f = g := funext fun n => by
  have hn := congrArg (coeff n) h; simp only [egf, coeff_mk] at hn
  exact_mod_cast (div_left_inj' (by positivity : (n.factorial : ℚ) ≠ 0)).1 hn

lemma egf_deriv (f : ℕ → ℤ) : derivative (R := ℚ) (egf f) = egf (fun n => f (n + 1)) := by
  ext n; rw [coeff_derivative, egf, coeff_mk, egf, coeff_mk, Nat.factorial_succ]; push_cast
  have : (n : ℚ) + 1 ≠ 0 := (by positivity); have : (n.factorial : ℚ) ≠ 0 := (by positivity); field_simp

lemma egf_mul (f g : ℕ → ℤ) : egf f * egf g = egf (fun n => ∑ j ∈ range (n + 1), (Nat.choose n j : ℤ) * f j * g (n - j)) := by
  ext n; rw [coeff_mul]
  change ∑ x ∈ HasAntidiagonal.antidiagonal n, coeff x.1 (egf f) * coeff x.2 (egf g) = _
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (egf f) * coeff j (egf g)) n]
  simp only [egf, coeff_mk, Int.cast_sum, sum_div]
  refine sum_congr rfl fun j hj => ?_
  push_cast; rw [Nat.cast_choose ℚ (Nat.lt_succ_iff.1 (mem_range.1 hj))]; field_simp <;> ring

lemma hdp_zero (g : ℕ → ℤ) : ∀ k n, n < k → hdivpow g k n = 0
  | 0, _, h => by omega
  | _ + 1, 0, _ => rfl
  | k + 1, m + 1, h => sum_eq_zero fun j hj => by rw [hdp_zero g k (m - j) (by have := mem_range.1 hj; omega), mul_zero]

lemma egf_hdp (g : ℕ → ℤ) (hg0 : g 0 = 0) : ∀ k, egf (hdivpow g k) = C ((k.factorial : ℚ)⁻¹) * (egf g) ^ k
  | 0 => by ext n; cases n <;> simp [egf, hdivpow, coeff_one]
  | k + 1 => by
    have ih := egf_hdp g hg0 k
    have hd : derivative (R := ℚ) (egf (hdivpow g (k + 1))) = derivative (R := ℚ) (C ((Nat.factorial (k + 1) : ℚ)⁻¹) * (egf g) ^ (k + 1)) := by
      rw [egf_deriv, show egf (fun n => hdivpow g (k + 1) (n + 1)) = egf (fun n => g (n + 1)) * egf (hdivpow g k) from (egf_mul _ _).symm,
        ih, ← egf_deriv, Derivation.leibniz, derivative_C, smul_zero, add_zero, Derivation.leibniz_pow]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
      rw [show ((k + 1 : ℕ) : PowerSeries ℚ) = C ((k + 1 : ℕ) : ℚ) by ext m; simp]
      have hfac : C ((Nat.factorial (k + 1) : ℚ)⁻¹) * C ((k + 1 : ℕ) : ℚ) = C ((k.factorial : ℚ)⁻¹) := by
        rw [← map_mul]; congr 1; rw [Nat.factorial_succ]; push_cast
        have : (k : ℚ) + 1 ≠ 0 := (by positivity); have : (k.factorial : ℚ) ≠ 0 := (by positivity); field_simp
      rw [← hfac]; ring
    ext n; cases n with
    | zero => simp [egf, hdivpow, hg0, zero_pow (Nat.succ_ne_zero k)]
    | succ m =>
      have h := congrArg (coeff m) hd; rw [coeff_derivative, coeff_derivative] at h
      exact mul_right_cancel₀ (by positivity : ((m : ℚ) + 1) ≠ 0) h

lemma egf_hs (g : ℕ → ℤ) (hg0 : g 0 = 0) : HasSubst (egf g) :=
  HasSubst.of_constantCoeff_zero (by change constantCoeff (egf g) = 0; rw [← coeff_zero_eq_constantCoeff, egf, coeff_mk, hg0]; simp)

lemma subst_egf (f g : ℕ → ℤ) (hg0 : g 0 = 0) : subst (egf g) (egf f) = egf (hcomp f g) := by
  ext n; rw [coeff_subst' (egf_hs g hg0), finsum_eq_sum_of_support_subset _ (s := range (n + 1))]
  · simp only [egf, coeff_mk, hcomp, Int.cast_sum, sum_div]
    refine sum_congr rfl fun k _ => ?_
    have hk := congrArg (coeff n) (egf_hdp g hg0 k); rw [coeff_C_mul, egf, coeff_mk] at hk
    rw [smul_eq_mul]
    calc (f k : ℚ) / k.factorial * coeff n (egf g ^ k) = (f k : ℚ) * ((k.factorial : ℚ)⁻¹ * coeff n (egf g ^ k)) := by ring
      _ = (f k : ℚ) * ((hdivpow g k n : ℚ) / n.factorial) := by rw [← hk]
      _ = ((f k * hdivpow g k n : ℤ) : ℚ) / n.factorial := by push_cast; ring
  · intro k hk; simp only [Function.mem_support, ne_eq] at hk
    by_contra hn; simp only [mem_coe, mem_range, not_lt] at hn
    have hk0 := congrArg (coeff n) (egf_hdp g hg0 k)
    rw [coeff_C_mul, egf, coeff_mk, hdp_zero g k n (by omega), Int.cast_zero, zero_div] at hk0
    exact hk (by rw [(mul_eq_zero.1 hk0.symm).resolve_left (by positivity : (k.factorial : ℚ)⁻¹ ≠ 0), smul_zero])

lemma exp_egf : exp ℚ = egf (fun _ => 1) := by ext n; rw [coeff_exp, egf, coeff_mk, Algebra.algebraMap_self, RingHom.id_apply, Int.cast_one]

lemma X_egf (f : ℕ → ℤ) : X * egf f = egf (fun n => if n = 0 then 0 else (n : ℤ) * f (n - 1)) := by
  ext n; cases n with
  | zero => simp [egf]
  | succ m =>
    rw [coeff_succ_X_mul, egf, coeff_mk, egf, coeff_mk]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast; have : (m : ℚ) + 1 ≠ 0 := (by positivity); have : (m.factorial : ℚ) ≠ 0 := (by positivity); field_simp

lemma hdp_mod2 {g1 g2 : ℕ → ℤ} {N : ℕ} (hg : ∀ m ≤ N, g1 m % 2 = g2 m % 2) :
    ∀ k n, n ≤ N → hdivpow g1 k n % 2 = hdivpow g2 k n % 2
  | 0, _, _ => rfl
  | _ + 1, 0, _ => rfl
  | k + 1, m + 1, hn => Int.ModEq.sum fun j hj =>
      Int.ModEq.mul (Int.ModEq.mul_left _ (hg (j + 1) (by have := mem_range.1 hj; omega))) (hdp_mod2 hg k (m - j) (by omega))

lemma hc_mod2 {f1 f2 g1 g2 : ℕ → ℤ} {N : ℕ} (hf : ∀ m ≤ N, f1 m % 2 = f2 m % 2)
    (hg : ∀ m ≤ N, g1 m % 2 = g2 m % 2) (n : ℕ) (hn : n ≤ N) : hcomp f1 g1 n % 2 = hcomp f2 g2 n % 2 :=
  Int.ModEq.sum fun k hk => Int.ModEq.mul (hf k (by have := mem_range.1 hk; omega)) (hdp_mod2 hg k n hn)

def f0 (n : ℕ) : ℤ := n
def idS (n : ℕ) : ℤ := if n = 1 then 1 else 0

lemma egf_idS : egf idS = X := by ext n; match n with | 0 => simp [egf, idS] | 1 => simp [egf, idS] | _ + 2 => simp [egf, idS, coeff_X]

lemma hcomp_f0_mod2 (n : ℕ) : hcomp f0 f0 n % 2 = idS n % 2 := by
  have hdp_f0 (k n : ℕ) : hdivpow f0 k n = (Nat.choose n k : ℤ) * (k : ℤ) ^ (n - k) := by
    have heq : egf (hdivpow f0 k) = egf (fun m => (Nat.choose m k : ℤ) * (k : ℤ) ^ (m - k)) := by
      have hf0 : egf f0 = X * exp ℚ := by rw [exp_egf, X_egf]; congr 1; ext m; cases m <;> simp [f0]
      have hexp : (exp ℚ) ^ k = egf (fun m => (k : ℤ) ^ m) := by
        induction k with
        | zero => ext m; cases m <;> simp [egf, coeff_one]
        | succ j ih =>
          rw [pow_succ, ih, exp_egf, egf_mul]; congr 1; funext m; rw [Nat.cast_succ, add_pow]; simp only [one_pow, mul_one]
          exact sum_congr rfl fun _ _ => mul_comm _ _
      rw [egf_hdp f0 rfl, hf0, mul_pow, hexp]; ext m
      rw [coeff_C_mul, coeff_X_pow_mul']; simp only [egf, coeff_mk]
      split_ifs with hkm
      · push_cast; rw [Nat.cast_choose ℚ hkm]; field_simp <;> ring
      · simp [Nat.choose_eq_zero_of_lt (by omega : m < k)]
    exact congrFun (egf_inj heq) n
  simp only [hcomp, f0, hdp_f0]
  have hterm : ∀ k ∈ range (n + 1), ((k : ℤ) * ((Nat.choose n k : ℤ) * (k : ℤ) ^ (n - k))) % 2 = ((k * Nat.choose n k : ℕ) : ℤ) % 2 := fun k _ => by
    have hpow : ∀ e : ℕ, ((k : ℤ) ^ (e + 1)) % 2 = (k : ℤ) % 2 := fun e => by
      induction e with
      | zero => simp
      | succ e ih => rw [pow_succ, Int.mul_emod, ih]; rcases Int.emod_two_eq_zero_or_one (k : ℤ) with h | h <;> simp [h]
    have h1 : ((k : ℤ) * (k : ℤ) ^ (n - k)) % 2 = (k : ℤ) % 2 := by rw [← pow_succ']; exact hpow (n - k)
    calc ((k : ℤ) * ((Nat.choose n k : ℤ) * (k : ℤ) ^ (n - k))) % 2 = ((Nat.choose n k : ℤ) * ((k : ℤ) * (k : ℤ) ^ (n - k))) % 2 := by ring_nf
      _ = ((Nat.choose n k : ℤ) % 2 * (((k : ℤ) * (k : ℤ) ^ (n - k)) % 2)) % 2 := Int.mul_emod _ _ _
      _ = ((Nat.choose n k : ℤ) % 2 * ((k : ℤ) % 2)) % 2 := by rw [h1]
      _ = ((Nat.choose n k : ℤ) * (k : ℤ)) % 2 := (Int.mul_emod _ _ _).symm
      _ = ((k * Nat.choose n k : ℕ) : ℤ) % 2 := by push_cast; ring_nf
  rw [sum_int_mod, sum_congr rfl hterm, ← sum_int_mod, ← Nat.cast_sum]
  rcases n with _ | _ | m
  · simp [idS]
  · simp [idS, sum_range_succ]
  · have hsum : ∑ k ∈ range (m + 2 + 1), k * Nat.choose (m + 2) k = (m + 2) * 2 ^ (m + 1) := by
      rw [sum_range_succ']; simp only [zero_mul, add_zero]
      have h (k : ℕ) : (k + 1) * Nat.choose (m + 2) (k + 1) = (m + 2) * Nat.choose (m + 1) k := by
        rw [Nat.mul_comm (k + 1), ← Nat.add_one_mul_choose_eq]
      simp_rw [h, ← mul_sum, Nat.sum_range_choose]
    rw [hsum]; simp only [idS, show m + 2 ≠ 1 by omega, ↓reduceIte, Int.zero_emod, pow_succ]
    rw [show (m + 2) * (2 ^ m * 2) = 2 * ((m + 2) * 2 ^ m) by ring]; push_cast; omega

end OMA.P_a396806

open OMA.S_oeis_a396806 OMA.P_a396806 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a396806.main := by
  intro a A hA ha0 heq
  change A = egf a at hA
  let B (k : ℕ) := (fun f : ℕ → ℤ => hcomp f a)^[k] a
  have step (k : ℕ) : B (k + 1) = hcomp (B k) a := Function.iterate_succ_apply' _ k _
  have hz (k : ℕ) : B k 0 = 0 := by induction k with | zero => exact ha0 | succ k ih => simp [step, hcomp, hdivpow, ih]
  have tr (k : ℕ) : (subst (egf a))^[k] (egf a) = egf (B k) := by
    induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, subst_egf _ _ ha0, step]
  have h : egf a = X * subst (egf (B 5)) (exp ℚ) := by rw [← tr 5, ← hA]; exact heq
  rw [exp_egf, subst_egf _ _ (hz 5), X_egf] at h
  have hrec := egf_inj h
  have hL : hcomp idS f0 = f0 := by apply egf_inj; rw [← subst_egf idS f0 rfl, egf_idS, subst_X (egf_hs f0 rfl)]
  have hR : hcomp (fun _ => 1) idS = fun _ => 1 := by apply egf_inj; rw [← subst_egf (fun _ => 1) idS (by simp [idS]), egf_idS, X_subst]
  have hmod2 : ∀ n : ℕ, a n % 2 = f0 n % 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [ha0, f0]
      · have hp : ∀ m ≤ n - 1, a m % 2 = f0 m % 2 := fun m hm => ih m (by omega)
        have toId {b : ℕ → ℤ} (hb : ∀ m ≤ n - 1, b m % 2 = f0 m % 2) : ∀ m ≤ n - 1, hcomp b a m % 2 = idS m % 2 :=
          fun m hm => (hc_mod2 hb hp m hm).trans (hcomp_f0_mod2 m)
        have toF {b : ℕ → ℤ} (hb : ∀ m ≤ n - 1, b m % 2 = idS m % 2) : ∀ m ≤ n - 1, hcomp b a m % 2 = f0 m % 2 :=
          fun m hm => by simpa only [hL] using hc_mod2 hb hp m hm
        have hB : ∀ m ≤ n - 1, B 5 m % 2 = idS m % 2 := toId (toF (toId (toF (toId hp))))
        have hexp1 : hcomp (fun _ => 1) (B 5) (n - 1) % 2 = 1 := by
          have := hc_mod2 (f1 := fun _ => 1) (f2 := fun _ => 1) (fun _ _ => rfl) hB (n - 1) le_rfl; rwa [hR] at this
        rw [congrFun hrec n, if_neg hn.ne', Int.mul_emod, hexp1, mul_one, Int.emod_emod]; rfl
  intro n _; have hm := hmod2 n; simp only [f0] at hm; rw [Int.odd_iff, Nat.odd_iff]; omega

import OMAStatements.S_oeis_a092305
import Mathlib

namespace OMA.P_oeis_a092305
open PowerSeries Finset OMA.S_oeis_a092305

def fs : ℕ → ℤ
  | 0 => 1
  | n + 1 => - ∑ j : Fin (n + 1), (((n + 1).choose j : ℕ) : ℤ) * 2 ^ (n - j) * fs j

noncomputable def ee (n : ℕ) : ℚ := (fs n : ℚ) / 2 ^ n
noncomputable def Es : PowerSeries ℚ := mk fun i => ee i / i.factorial
noncomputable def PP (n : ℕ) (x : ℚ) : ℚ := ∑ i ∈ range (n + 1), (n.choose i : ℚ) * ee i * x ^ (n - i)
def ss (p n : ℕ) : ℤ := ∑ i ∈ range p, (-1) ^ i * (i : ℤ) ^ n

lemma coeff_ee_mul (x : ℚ) (n : ℕ) :
    coeff n (Es * rescale x (exp ℚ)) * n.factorial = PP n x := by
  rw [Es, PP, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  simp only [coeff_mk, coeff_rescale, coeff_exp]
  rw [Nat.cast_choose ℚ (by simp at hi; omega)]; simp; field_simp

lemma Es_mul : Es * (exp ℚ + 1) = 2 := by
  ext n
  have h := coeff_ee_mul 1 n
  rw [rescale_one] at h; simp only [RingHom.id_apply, PP, one_pow, mul_one] at h
  have key : ∑ i ∈ range (n + 1), (n.choose i : ℚ) * ee i + ee n = if n = 0 then 2 else 0 := by
    rcases n with _ | m
    · simp [ee, fs]; norm_num
    · rw [if_neg (by omega), sum_range_succ]
      have hm : ee (m + 1) = -(1 / 2) * ∑ j ∈ range (m + 1), ((m + 1).choose j : ℚ) * ee j := by
        rw [ee, fs, Fin.sum_univ_eq_sum_range (fun j => (((m + 1).choose j : ℕ) : ℤ) * 2 ^ (m - j) * fs j)]
        push_cast; rw [neg_div, sum_div, mul_sum, ← sum_neg_distrib]
        refine sum_congr rfl fun j hj => ?_
        have h2 : (2 : ℚ) ^ (m - j) * 2 ^ j = 2 ^ m := by rw [← pow_add]; congr 1; simp at hj; omega
        unfold ee; field_simp; rw [pow_succ, ← h2]; ring
      rw [hm]; simp; ring
  rw [mul_add, map_add, mul_one, ← map_ofNat C 2, coeff_C]
  rw [← h] at key; simp only [Es, coeff_mk] at key ⊢
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  rcases n with _ | m
  · simp at key ⊢; linarith
  · rw [if_neg (by omega)] at key ⊢; field_simp; linarith

lemma genocchi_all (n : ℕ) : 2 * (1 - 2 ^ (n + 1)) * bernoulli (n + 1) = (n + 1) * ee n := by
  let Gs : PowerSeries ℚ := 2 * bernoulliPowerSeries ℚ - 2 * rescale (2 : ℚ) (bernoulliPowerSeries ℚ)
  have hGmul : Gs * (exp ℚ + 1) = 2 * X := by
    have h1 := bernoulliPowerSeries_mul_exp_sub_one ℚ
    have h2 := congrArg (rescale (2 : ℚ)) h1
    have he : rescale (2 : ℚ) (exp ℚ) = exp ℚ * exp ℚ := by
      have := exp_mul_exp_eq_exp_add (A := ℚ) 1 1
      rw [rescale_one, RingHom.id_apply] at this; norm_num at this; exact this.symm
    rw [map_mul, map_sub, map_one, rescale_X, he, map_ofNat C 2] at h2
    refine mul_right_cancel₀ (b := exp ℚ - 1) (fun h => by simpa using congrArg (coeff 1) h) ?_
    linear_combination (2 * (exp ℚ + 1)) * h1 - 2 * h2
  have hGeq : Gs = X * Es :=
    mul_right_cancel₀ (b := exp ℚ + 1) (fun h => by simpa using congrArg (coeff 0) h) (by rw [hGmul, mul_assoc, Es_mul, mul_comm])
  have h := congrArg (coeff (n + 1)) hGeq
  rw [coeff_succ_X_mul] at h
  simp only [Gs, Es, coeff_mk, map_sub, bernoulliPowerSeries] at h
  rw [(map_ofNat C 2).symm, coeff_C_mul, coeff_C_mul, coeff_mk] at h
  simp only [coeff_rescale, coeff_mk, Algebra.algebraMap_self, RingHom.id_apply] at h
  have hf : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
  have hf2 : (n.factorial : ℚ) ≠ 0 := by positivity
  rw [Nat.factorial_succ] at h hf; push_cast at h hf; field_simp at h; linear_combination h

lemma cong_fs (p : ℕ) (hp : Odd p) (n : ℕ) :
    ((2 * fs n : ℤ) : ZMod p) = ((2 ^ (n + 1) * ss p n : ℤ) : ZMod p) := by
  have hshift (x : ℚ) : PP n (x + 1) + PP n x = 2 * x ^ n := by
    have he : rescale (x + 1) (exp ℚ) = rescale x (exp ℚ) * exp ℚ := by
      have := exp_mul_exp_eq_exp_add (A := ℚ) x 1; rw [rescale_one, RingHom.id_apply] at this; exact this.symm
    have hs : Es * rescale (x + 1) (exp ℚ) + Es * rescale x (exp ℚ) = C (2 : ℚ) * rescale x (exp ℚ) := by
      rw [he, map_ofNat C 2, ← Es_mul]; ring
    have h := congrArg (fun f => coeff n f * (n.factorial : ℚ)) hs
    simp only [map_add, add_mul, coeff_ee_mul, coeff_C_mul, coeff_rescale, coeff_exp] at h
    have hf : (n.factorial : ℚ) ≠ 0 := by positivity
    rw [h]; simp; field_simp
  have htele : ∀ x : ℕ, (-1) ^ x * PP n x = PP n 0 - 2 * ∑ i ∈ range x, (-1 : ℚ) ^ i * (i : ℚ) ^ n := fun x => by
    induction x with
    | zero => simp
    | succ x ih => rw [sum_range_succ, pow_succ]; push_cast; linear_combination (-(-1 : ℚ) ^ x) * hshift x + ih
  have h1 := htele p
  have hP0 : PP n 0 = ee n := by
    rw [PP, sum_range_succ, sum_eq_zero]
    · simp
    · intro i hi; simp at hi; rw [zero_pow (by omega)]; simp
  rw [hP0, Odd.neg_one_pow hp] at h1
  have hq : (∑ i ∈ range (n + 1), ((n.choose i : ℤ) * fs i * 2 ^ (n - i) * (p : ℤ) ^ (n - i) : ℤ)
      + fs n : ℚ) = ((2 ^ (n + 1) * ss p n : ℤ) : ℚ) := by
    have h2 : (2 : ℚ) ^ n * PP n p = ∑ i ∈ range (n + 1),
        ((n.choose i : ℤ) * fs i * 2 ^ (n - i) * (p : ℤ) ^ (n - i) : ℤ) := by
      rw [PP, mul_sum]; push_cast
      refine sum_congr rfl fun i hi => ?_
      have h2 : (2 : ℚ) ^ (n - i) * 2 ^ i = 2 ^ n := by rw [← pow_add]; congr 1; simp at hi; omega
      unfold ee; rw [← h2]; field_simp
    have h3 : (2 : ℚ) ^ n * ee n = fs n := by unfold ee; field_simp
    rw [← h2, ss]; push_cast; rw [← h3]; linear_combination (-(2 : ℚ) ^ n) * h1
  have hz := congrArg (Int.cast : ℤ → ZMod p) (Int.cast_injective (α := ℚ) (by exact_mod_cast hq))
  push_cast at hz; rw [ZMod.natCast_self, sum_range_succ, sum_eq_zero] at hz
  · push_cast; rw [← hz]; simp; ring
  · intro i hi; simp at hi; rw [zero_pow (by omega)]; simp

lemma genocchi_int (k : ℕ) : ∃ g : ℤ, genocchi k = g := by
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  set P := (range (2 * k + 2)).filter fun p => p.Prime ∧ (p - 1) ∣ 2 * k
  have hw : ∀ q ∈ P, (2 * (1 - 4 ^ k) : ℚ) / q = (((2 * (1 - 4 ^ k) : ℤ) / q : ℤ) : ℚ) := fun q hq => by
    simp only [P, mem_filter] at hq
    have hdvd : (q : ℤ) ∣ 2 * (1 - 4 ^ k) := by
      have := Fact.mk hq.2.1; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      by_cases h2 : q = 2
      · subst h2; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
      · have hne : (2 : ZMod q) ≠ 0 := fun h =>
          h2 ((Nat.prime_dvd_prime_iff_eq hq.2.1 Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 q).1 (by exact_mod_cast h)))
        obtain ⟨c, hc⟩ := hq.2.2
        have h4 : (4 : ZMod q) ^ k = 1 := by
          rw [show (4 : ZMod q) = 2 ^ 2 by norm_num, ← pow_mul, hc, pow_mul, ZMod.pow_card_sub_one_eq_one hne, one_pow]
        rw [h4]; simp
    rw [Int.cast_div hdvd (by exact_mod_cast hq.2.1.ne_zero)]; push_cast; rfl
  refine ⟨2 * (1 - 4 ^ k) * z - ∑ q ∈ P, (2 * (1 - 4 ^ k) : ℤ) / q, ?_⟩
  rw [genocchi, show bernoulli (2 * k) = z - ∑ q ∈ P, (1 : ℚ) / q by rw [hz]; ring]
  push_cast; rw [← sum_congr rfl hw, mul_sub, mul_sum]; congr 1
  exact sum_congr rfl fun q _ => by ring

lemma period_gen (p t : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hx : ∀ x : ZMod p, x ^ (2 * t + 1) = x) (ht : (2 * t : ZMod p) = 0) : IsPeriod p t := by
  have hne : (2 : ZMod p) ≠ 0 := fun h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)))
  have gmod (m : ℕ) (g : ℤ) (hg : genocchi (m + 1) = g) :
      (g : ZMod p) = (2 * (m + 1) : ZMod p) * ((ss p (2 * m + 1) : ℤ) : ZMod p) := by
    have hq : ((2 ^ (2 * m + 1) * g : ℤ) : ℚ) = ((2 * (m + 1) * fs (2 * m + 1) : ℤ) : ℚ) := by
      push_cast; rw [← hg]; unfold genocchi at *; push_cast at *
      rw [show (4 : ℚ) ^ (m + 1) = 2 ^ (2 * m + 1 + 1) by rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]; norm_num,
        show 2 * (m + 1) = 2 * m + 1 + 1 by ring, genocchi_all]; unfold ee; push_cast; field_simp; ring
    have hz := congrArg (Int.cast : ℤ → ZMod p) (Int.cast_injective hq)
    have hc := cong_fs p ((Fact.out : p.Prime).odd_of_ne_two hp2) (2 * m + 1)
    push_cast at hz hc
    refine mul_left_cancel₀ (pow_ne_zero (2 * m + 1 + 1) hne) ?_
    linear_combination (2 : ZMod p) * hz + (2 * (m + 1) : ZMod p) * hc
  refine ⟨1, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨g1, hg1⟩ := genocchi_int (m + 1)
  obtain ⟨g2, hg2⟩ := genocchi_int (m + 1 + t)
  have e1 := gmod m g1 hg1
  have e2 := gmod (m + t) g2 (by rw [← hg2]; congr 1; ring)
  have hsp : ((ss p (2 * (m + t) + 1) : ℤ) : ZMod p) = ((ss p (2 * m + 1) : ℤ) : ZMod p) := by
    unfold ss; push_cast
    refine sum_congr rfl fun i _ => by
      congr 1; rw [show 2 * (m + t) + 1 = 2 * m + (2 * t + 1) by ring, pow_add, hx, pow_succ]
  rw [hsp] at e2
  have hd : ((g1 - g2 : ℤ) : ZMod p) = 0 := by
    push_cast; rw [e1, e2]; push_cast; linear_combination (-(ss p (2 * m + 1) : ZMod p)) * ht
  obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hd
  refine AddCommGroup.modEq_iff_zsmul'.2 ⟨z, ?_⟩
  rw [hg1, hg2, zsmul_eq_mul]
  have := congrArg (Int.cast : ℤ → ℚ) hz; push_cast at this; linear_combination this

end OMA.P_oeis_a092305

open OMA.S_oeis_a092305 OMA.P_oeis_a092305 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a092305.main) := by
  have p3 : ∀ x : ZMod 3, x ^ (2 * 21 + 1) = x := by decide
  have p7 : ∀ x : ZMod 7, x ^ (2 * 21 + 1) = x := by decide
  have t3 : (2 * ((21 : ℕ) : ZMod 3)) = 0 := by decide
  have t7 : (2 * ((21 : ℕ) : ZMod 7)) = 0 := by decide
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨k1, hk1⟩ := period_gen 3 21 (by norm_num) p3 t3
  obtain ⟨k2, hk2⟩ := period_gen 7 21 (by norm_num) p7 t7
  have hp21 : IsPeriod 21 21 := ⟨max k1 k2, fun k hk => by
    obtain ⟨z1, hz1⟩ := AddCommGroup.modEq_iff_zsmul'.1 (hk1 k (le_of_max_le_left hk))
    obtain ⟨z2, hz2⟩ := AddCommGroup.modEq_iff_zsmul'.1 (hk2 k (le_of_max_le_right hk))
    have hz : (z1 * 3 : ℤ) = z2 * 7 := by
      exact_mod_cast (by push_cast; simp only [zsmul_eq_mul] at hz1 hz2; norm_num at hz1 hz2; linarith : ((z1 * 3 : ℤ) : ℚ) = ((z2 * 7 : ℤ) : ℚ))
    obtain ⟨w, hw⟩ : (7 : ℤ) ∣ z1 := by omega
    refine AddCommGroup.modEq_iff_zsmul'.2 ⟨w, ?_⟩
    rw [hz1, hw]; simp only [zsmul_eq_mul]; push_cast; norm_num; ring⟩
  have hle : a 10 ≤ 21 := Nat.sInf_le ⟨by norm_num, hp21⟩
  have hf10 : formula 10 = 63 := by
    have h : (2 * 10 + 1).primeFactors = {3, 7} := by
      rw [show 2 * 10 + 1 = 3 * 7 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]; rfl
    simp [formula, h]
  intro h; have := (h 10).1.trans hf10; omega

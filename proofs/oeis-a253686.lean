import OMAStatements.S_oeis_a253686

namespace OMA.P_a253686
open OMA.S_oeis_a253686

noncomputable def emb (q : ℕ) : Zsqrtd (q : ℤ) →+* ℝ :=
  Zsqrtd.lift ⟨Real.sqrt (q : ℝ), by rw [← sq, Real.sq_sqrt (by positivity)]; norm_cast⟩

lemma nonsq {q : ℕ} (hq : Squarefree q) (h : 1 < q) (n : ℤ) : (q : ℤ) ≠ n * n := fun hn => by
  have he : q = n.natAbs * n.natAbs := by simpa [Int.natAbs_mul] using congrArg Int.natAbs hn
  have hu := Nat.isUnit_iff.1 (hq n.natAbs (he ▸ dvd_rfl)); simp [hu] at he; omega

lemma intFac (a b c A : ℤ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hA : 1 ≤ A) (hA' : A ≤ 5)
    (hab₂ : a % 2 = b % 2) (hbc₂ : b % 2 = c % 2) (hp : a * b * c * (a + b + c) = 16 * A ^ 2) : False := by
  by_cases he : a % 2 = 0
  · set u := a / 2; set v := b / 2; set w := c / 2
    rw [show a = 2 * u by omega, show b = 2 * v by omega, show c = 2 * w by omega] at hp
    have hh : u * v * w * (u + v + w) = A ^ 2 := by nlinarith only [hp]
    have hm : A ^ 2 ≤ 25 := by nlinarith
    have hu : 1 ≤ u := by omega
    have hv : 1 ≤ v := by omega
    have hw : 1 ≤ w := by omega
    have hu' : u ≤ 1 := by by_contra! h; have : 2 * 2 * 2 * (2 + 2 + 2) ≤ u * v * w * (u + v + w) := (by gcongr <;> omega); omega
    have hv' : v ≤ 2 := by by_contra! h; have : 1 * 3 * 3 * (1 + 3 + 3) ≤ u * v * w * (u + v + w) := (by gcongr <;> omega); omega
    have hw' : w ≤ 4 := by by_contra! h; have : 1 * 1 * 5 * (1 + 1 + 5) ≤ u * v * w * (u + v + w) := (by gcongr <;> omega); omega
    interval_cases u; interval_cases v <;> interval_cases w <;> interval_cases A <;> norm_num at hh
  · have hh : (a * b * c * (a + b + c)) % 2 = (16 * A ^ 2) % 2 := congrArg (· % 2) hp
    rw [Int.mul_emod (a * b * c), Int.mul_emod (a * b), Int.mul_emod a, Int.mul_emod 16] at hh
    rw [show a % 2 = 1 by omega, show b % 2 = 1 by omega, show c % 2 = 1 by omega, show (a + b + c) % 2 = 1 by omega] at hh
    norm_num at hh

lemma facBnd {q A : ℕ} (hq : Squarefree q) (hl : 10 ^ 40 < q) (hA : 1 ≤ A) (hA' : A < 6)
    (a b c : Zsqrtd (q : ℤ)) (ha : 0 < emb q a) (hab : emb q a ≤ emb q b) (hbc : emb q b ≤ emb q c)
    (hp : a * b * c * (a + b + c) = (16 : Zsqrtd (q : ℤ)) * (A : Zsqrtd (q : ℤ)) ^ 2) :
    a.im = 0 ∧ b.im = 0 ∧ c.im = 0 := by
  let E := emb q; let P := a + b + c; let N : ℝ := 160000
  have hn (u : Zsqrtd (q : ℤ)) : (u.norm : ℝ) = E u * E (star u) := by
    rw [← map_mul, ← Zsqrtd.norm_eq_mul_conj, map_intCast]
  have hlow (u : Zsqrtd (q : ℤ)) (hu : 0 < E u) : 1 ≤ E u * |E (star u)| := by
    rw [← abs_of_pos hu, ← abs_mul, ← hn, ← Int.cast_abs]
    have hne : u.norm ≠ 0 := by rw [ne_eq, Zsqrtd.norm_eq_zero (nonsq hq (by omega))]; intro h; simp [h] at hu
    exact_mod_cast (show 1 ≤ |u.norm| by have := abs_pos.2 hne; omega)
  change 0 < E a at ha; change E a ≤ E b at hab; change E b ≤ E c at hbc
  have hb : 0 < E b := ha.trans_le hab
  have hc : 0 < E c := hb.trans_le hbc
  have hsum : E P = E a + E b + E c := by simp [P]
  have hcp : E c ≤ E P := by linarith
  have hbp := hbc.trans hcp
  have hP : 0 < E P := hc.trans_le hcp
  have hreal : E a * E b * E c * E P = 16 * (A : ℝ) ^ 2 := by
    simpa only [map_mul, map_pow, map_natCast, map_ofNat] using congrArg E hp
  have hAi : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hAs : (A : ℝ) ≤ 5 := by exact_mod_cast (show A ≤ 5 by omega)
  have hC : 1 ≤ 16 * (A : ℝ) ^ 2 := by nlinarith
  have hD : 16 * (A : ℝ) ^ 2 ≤ 400 := by nlinarith
  have hnorm : (E a * |E (star a)|) * (E b * |E (star b)|) * (E c * |E (star c)|) * (E P * |E (star P)|) ≤ N := by
    have hprod := congrArg (fun u : Zsqrtd (q : ℤ) => |(u.norm : ℝ)|) hp
    change |((a * b * c * P).norm : ℝ)| = _ at hprod
    simp only [Zsqrtd.norm_mul, Zsqrtd.norm_natCast, show (16 : Zsqrtd (q : ℤ)) = (16 : ℕ) by rfl,
      pow_two, Int.cast_mul, Int.cast_natCast, abs_mul, hn, abs_of_pos ha, abs_of_pos hb,
      abs_of_pos hc, abs_of_pos hP] at hprod
    have h1 : (E a * |E (star a)|) * (E b * |E (star b)|) * (E c * |E (star c)|) * (E P * |E (star P)|) = (16 * (A : ℝ) ^ 2) ^ 2 := by
      rw [hprod]; simp only [abs_of_nonneg (Nat.cast_nonneg A : (0 : ℝ) ≤ A), abs_of_nonneg (by positivity : (0 : ℝ) ≤ (16 : ℕ))]; push_cast; ring
    rw [h1]; nlinarith [show N = 400 ^ 2 by norm_num [N]]
  have la := hlow a ha; have lb := hlow b hb; have lc := hlow c hc; have lp := hlow P hP
  have hN : 0 < N := by norm_num [N]
  have ua : E a * |E (star a)| ≤ N := by apply le_trans _ hnorm; (conv_lhs => rw [show E a * |E (star a)| = (E a * |E (star a)|) * 1 * 1 * 1 by ring]); gcongr
  have ub : E b * |E (star b)| ≤ N := by apply le_trans _ hnorm; (conv_lhs => rw [show E b * |E (star b)| = 1 * (E b * |E (star b)|) * 1 * 1 by ring]); gcongr
  have uc : E c * |E (star c)| ≤ N := by apply le_trans _ hnorm; (conv_lhs => rw [show E c * |E (star c)| = 1 * 1 * (E c * |E (star c)|) * 1 by ring]); gcongr
  have up : E P * |E (star P)| ≤ N := by apply le_trans _ hnorm; (conv_lhs => rw [show E P * |E (star P)| = 1 * 1 * 1 * (E P * |E (star P)|) by ring]); gcongr
  have hstar : E (star P) = E (star a) + E (star b) + E (star c) := by simp [P, star_add]
  have hrat1 : E b ≤ 3 * N * E a := by
    have t : |E (star a)| ≤ |E (star P)| + |E (star b)| + |E (star c)| := by
      rw [show E (star a) = E (star P) + -E (star b) + -E (star c) by linarith]
      simpa using (abs_add_le (E (star P) + -E (star b)) (-E (star c))).trans (add_le_add_left (abs_add_le _ _) _)
    have t1 : E b * |E (star a)| ≤ 3 * N := by
      have v1 : E b * |E (star P)| ≤ N := (by gcongr : _ ≤ E P * |E (star P)|).trans up
      have v2 : E b * |E (star c)| ≤ N := (by gcongr : _ ≤ E c * |E (star c)|).trans uc
      have : E b * |E (star a)| ≤ E b * (|E (star P)| + |E (star b)| + |E (star c)|) := by gcongr
      linarith
    calc E b ≤ E b * (E a * |E (star a)|) := by simpa using mul_le_mul_of_nonneg_left la hb.le
      _ = E a * (E b * |E (star a)|) := by ring
      _ ≤ 3 * N * E a := by rw [mul_comm (3 * N)]; gcongr
  have hrat2 : E c ≤ 4 * N * E b := by
    have t : |E (star (a + b))| ≤ |E (star P)| + |E (star c)| := by
      rw [show E (star (a + b)) = E (star P) + -E (star c) by simp [star_add]; linarith]
      simpa using abs_add_le (E (star P)) (-E (star c))
    have t1 : E c * |E (star (a + b))| ≤ 2 * N := by
      have v : E c * |E (star P)| ≤ N := (by gcongr : _ ≤ E P * |E (star P)|).trans up
      have : E c * |E (star (a + b))| ≤ E c * (|E (star P)| + |E (star c)|) := by gcongr
      linarith
    have l2 := hlow (a + b) (by simp; linarith)
    have : E (a + b) ≤ 2 * E b := by simp; linarith
    calc E c ≤ E c * (E (a + b) * |E (star (a + b))|) := by simpa using mul_le_mul_of_nonneg_left l2 hc.le
      _ = E (a + b) * (E c * |E (star (a + b))|) := by ring
      _ ≤ (2 * E b) * (2 * N) := by gcongr
      _ = 4 * N * E b := by ring
  have hmax : E P ≤ 36 * N ^ 2 * E a := by
    calc E P ≤ 3 * E c := by linarith
      _ ≤ 3 * (4 * N * (3 * N * E a)) := mul_le_mul_of_nonneg_left (hrat2.trans (by gcongr)) (by norm_num)
      _ = 36 * N ^ 2 * E a := by ring
  have hsmall : E a ≤ 5 := by
    by_contra! hh
    have : (5 : ℝ) * 5 * 5 * 5 ≤ E a * E b * E c * E P := by gcongr <;> linarith
    linarith
  have hbig : 1 ≤ E P := by
    by_contra! hh
    have : E a * E b * E c * E P < 1 * 1 * 1 * 1 := by gcongr <;> linarith
    linarith
  have hs : (10 ^ 20 : ℝ) < Real.sqrt (q : ℝ) := by
    have hq' : (10 ^ 40 : ℝ) < q := by exact_mod_cast hl
    have := Real.sq_sqrt (by positivity : 0 ≤ (q : ℝ))
    by_contra! hh; have : Real.sqrt (q : ℝ) ^ 2 ≤ (10 ^ 20 : ℝ) ^ 2 := by gcongr
    norm_num at *; linarith
  have integral (u : Zsqrtd (q : ℤ)) (hu : E a ≤ E u) (hu' : E u ≤ E P) (huN : E u * |E (star u)| ≤ N) : u.im = 0 := by
    have eu : E u ≤ 180 * N ^ 2 := hu'.trans (hmax.trans (by nlinarith))
    have ec : |E (star u)| ≤ 36 * N ^ 3 := by
      have : 1 ≤ 36 * N ^ 2 * E u := hbig.trans (hmax.trans (by gcongr))
      calc |E (star u)| ≤ (36 * N ^ 2 * E u) * |E (star u)| := by simpa using mul_le_mul_of_nonneg_right this (abs_nonneg _)
        _ = (36 * N ^ 2) * (E u * |E (star u)|) := by ring
        _ ≤ (36 * N ^ 2) * N := by gcongr
        _ = 36 * N ^ 3 := by ring
    have hdiff : E u - E (star u) = 2 * (u.im : ℝ) * Real.sqrt (q : ℝ) := by
      change (u.re : ℝ) + u.im * Real.sqrt (q : ℝ) - ((star u).re + (star u).im * Real.sqrt (q : ℝ)) = _
      simp only [Zsqrtd.re_star, Zsqrtd.im_star, Int.cast_neg]; ring
    by_contra hi
    have hi' : (1 : ℝ) ≤ |(u.im : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast (show 1 ≤ |u.im| by have := abs_pos.2 hi; omega)
    have hh : |E u - E (star u)| ≤ 180 * N ^ 2 + 36 * N ^ 3 := by
      have t := abs_add_le (E u) (-E (star u))
      rw [← sub_eq_add_neg, abs_neg, abs_of_pos (ha.trans_le hu)] at t; linarith
    rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hh
    have : 2 * 1 * Real.sqrt (q : ℝ) ≤ 2 * |(u.im : ℝ)| * Real.sqrt (q : ℝ) := by gcongr
    norm_num [N] at hh; linarith
  exact ⟨integral a le_rfl (hab.trans (hbc.trans hcp)) ua, integral b hab (hbc.trans hcp) ub, integral c (hab.trans hbc) hcp uc⟩

lemma noLarge {q A : ℕ} (hq : Squarefree q) (hl : 10 ^ 40 < q) (hA : 1 ≤ A) (hA' : A < 6)
    (x y z : Zsqrtd (q : ℤ)) (hx : 0 < emb q x) (hy : 0 < emb q y) (hz : 0 < emb q z)
    (he : heron16 (emb q x) (emb q y) (emb q z) = 16 * (A : ℝ) ^ 2) : False := by
  let E := emb q
  change 0 < E x at hx; change 0 < E y at hy; change 0 < E z at hz; change heron16 (E x) (E y) (E z) = _ at he
  wlog hxy : E y ≤ E x generalizing x y z
  · exact this y x z hy hx hz ((by unfold heron16; ring : heron16 (E y) (E x) (E z) = heron16 (E x) (E y) (E z)).trans he) (le_of_not_ge hxy)
  wlog hyz : E z ≤ E y generalizing x y z
  · by_cases hxz : E z ≤ E x
    · exact this x z y hx hz hy ((by unfold heron16; ring : heron16 (E x) (E z) (E y) = heron16 (E x) (E y) (E z)).trans he) hxz (le_of_not_ge hyz)
    · exact this z x y hz hx hy ((by unfold heron16; ring : heron16 (E z) (E x) (E y) = heron16 (E x) (E y) (E z)).trans he) (le_of_not_ge hxz) hxy
  let a := -x + y + z; let b := x - y + z; let c := x + y - z
  have ha0 : E a = -E x + E y + E z := by simp [a]
  have hb0 : E b = E x - E y + E z := by simp [b]
  have hc0 : E c = E x + E y - E z := by simp [c]
  have hab : E a ≤ E b := by linarith
  have hbc : E b ≤ E c := by linarith
  have hb : 0 < E b := by linarith
  have hc : 0 < E c := hb.trans_le hbc
  have hprod : E a * E b * E c * (E a + E b + E c) = 16 * (A : ℝ) ^ 2 := by unfold heron16 at he; rw [ha0, hb0, hc0]; linear_combination he
  have ha : 0 < E a := by
    by_contra! h
    have : E a * E b * E c * (E a + E b + E c) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hb.le) hc.le) (by linarith)
    have : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
    nlinarith
  have hring : a * b * c * (a + b + c) = (16 : Zsqrtd (q : ℤ)) * (A : Zsqrtd (q : ℤ)) ^ 2 := by
    have hinj : Function.Injective E := Zsqrtd.lift_injective _ (nonsq hq (by omega))
    exact hinj (by simpa only [map_mul, map_add, map_pow, map_ofNat, map_natCast] using hprod)
  obtain ⟨hai, hbi, hci⟩ := facBnd hq hl hA hA' a b c ha hab hbc hring
  have hint (u : Zsqrtd (q : ℤ)) (hu : u.im = 0) : E u = (u.re : ℝ) := by change (u.re : ℝ) + u.im * Real.sqrt (q : ℝ) = _; simp [hu]
  rw [hint a hai] at ha hab hprod; rw [hint b hbi] at hab hbc hprod; rw [hint c hci] at hbc hprod
  exact intFac a.re b.re c.re A (by exact_mod_cast ha) (by exact_mod_cast hab) (by exact_mod_cast hbc)
    (by exact_mod_cast hA) (by omega)
    (by simp [a, b, Zsqrtd.re_add, Zsqrtd.re_sub, Zsqrtd.re_neg]; omega)
    (by simp [b, c, Zsqrtd.re_add, Zsqrtd.re_sub]; omega) (by exact_mod_cast hprod)

end OMA.P_a253686

theorem OMA.solution : type_of% @OMA.S_oeis_a253686.main := fun A hA hA' =>
  (Set.finite_Iic (10 ^ 40 : ℕ)).subset fun q h => by
    change q ≤ 10 ^ 40; by_contra! hl
    obtain ⟨hq, a, b, c, d, e, f, hx, hy, hz, he⟩ := h
    exact OMA.P_a253686.noLarge hq hl hA hA' ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ hx hy hz he

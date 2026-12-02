import OMAStatements.S_oeis_a329232
import Mathlib

namespace OMA.A329232Proof
open OMA.S_oeis_a329232

def tri : ℕ → ℕ | 0 => 0 | i + 1 => tri i + (i + 1)
lemma tri_succ (i : ℕ) : tri (i + 1) = tri i + (i + 1) := rfl
lemma hop_snd (n j : ℕ) (s : ℕ × (ℕ → ℕ)) : (hop n j s).2 = Function.update s.2 (hop n j s).1 (s.2 (hop n j s).1 + 1) := rfl

lemma two_mul_tri (i : ℕ) : 2 * tri i = i * (i + 1) := by
  induction i with | zero => rfl | succ i ih => rw [tri, mul_add, ih]; ring

lemma tri_add_two_mul (x m : ℕ) : tri (x + 2 * m) = tri x + m * (2 * x + 2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [show x + 2 * (m + 1) = x + 2 * m + 1 + 1 by ring, tri, tri, ih]; ring

lemma tri_mod_inj (m i j : ℕ) (hij : i < j) (hj : j < 2 ^ m) : tri i % 2 ^ m ≠ tri j % 2 ^ m := by
  intro h; obtain ⟨e, rfl⟩ : ∃ e, j = i + e := ⟨j - i, by omega⟩
  have hle : ∀ e, tri i ≤ tri (i + e) := fun e => by induction e with | zero => rfl | succ e ih => rw [← Nat.add_assoc, tri_succ]; omega
  obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' (hle e)).mp h
  have h2 : 2 * tri (i + e) = 2 * tri i + e * (2 * i + e + 1) := by rw [two_mul_tri, two_mul_tri]; ring
  have hdvd : 2 ^ (m + 1) ∣ e * (2 * i + e + 1) := ⟨c, by rw [show e * (2 * i + e + 1) = 2 * (2 ^ m * c) by have := hle e; omega]; ring⟩
  have hN2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  rcases Nat.even_or_odd e with ⟨t, ht⟩ | he_odd
  · have h3 := (Nat.Coprime.pow_left (m + 1) (Nat.coprime_two_left.mpr ⟨i + t, by omega⟩)).dvd_of_dvd_mul_right hdvd
    have := Nat.le_of_dvd (by omega) h3; omega
  · have h3 := (Nat.Coprime.pow_left (m + 1) (Nat.coprime_two_left.mpr he_odd)).dvd_of_dvd_mul_left hdvd
    have := Nat.le_of_dvd (by omega) h3; omega

lemma cnt_mono' (n k l q : ℕ) (hkl : k ≤ l) : (state n k).2 q ≤ (state n l).2 q := by
  induction hkl with
  | refl => rfl
  | step _ ih =>
    refine ih.trans ?_; show (state n _).2 q ≤ (hop n _ (state n _)).2 q
    rw [hop_snd, Function.update_apply]; split_ifs with h
    · rw [h]; exact Nat.le_succ _
    · rfl

lemma cnt_pos_of_le (n i k : ℕ) (hik : i ≤ k) : 0 < (state n k).2 (state n i).1 := by
  have hself : 0 < (state n i).2 (state n i).1 := by
    cases i with
    | zero => show 0 < (if (0 : ℕ) = 0 then 1 else 0); simp
    | succ k =>
      show 0 < (hop n (k + 1) (state n k)).2 (hop n (k + 1) (state n k)).1
      rw [hop_snd, Function.update_apply, if_pos rfl]; exact Nat.succ_pos _
  exact lt_of_lt_of_le hself (cnt_mono' n i k _ hik)

lemma visited_of_cnt_pos (n : ℕ) : ∀ k q, 0 < (state n k).2 q → ∃ i, i ≤ k ∧ (state n i).1 = q
  | 0, q, h => by
    have h' : 0 < (if q = 0 then 1 else 0) := h
    split_ifs at h' with hq <;> [exact ⟨0, le_refl 0, hq.symm⟩; exact absurd h' (lt_irrefl 0)]
  | k + 1, q, h => by
    have h' : 0 < (hop n (k + 1) (state n k)).2 q := h
    rw [hop_snd, Function.update_apply] at h'
    split_ifs at h' with hq
    · exact ⟨k + 1, le_refl _, hq.symm⟩
    · obtain ⟨i, hi, hiq⟩ := visited_of_cnt_pos n k q h'; exact ⟨i, by omega, hiq⟩

lemma fst_eq_tri (n K : ℕ) (h : ∀ k, k < K → ¬ CCW n k) : ∀ k, k ≤ K → (state n k).1 = tri k % n
  | 0, _ => by show 0 = 0 % n; simp
  | k + 1, hk => by
    have h' : ¬ ((state n k).2 (((state n k).1 + (n - (k + 1) % n)) % n) <
        (state n k).2 (((state n k).1 + (k + 1)) % n)) := h k (by omega)
    have hstep : (state n (k + 1)).1 = ((state n k).1 + (k + 1)) % n := by
      change (if _ then _ else _) = _; rw [if_neg h']
    rw [hstep, fst_eq_tri n K h k (by omega), tri, Nat.mod_add_mod]

lemma pow_two_dir_data (m : ℕ) : ∀ k, (∀ i, i < k → ¬ AllVisited (2 ^ m) i) → ¬ CCW (2 ^ m) k := by
  have hkey : ∀ k, k + 1 < 2 ^ m → ¬ CCW (2 ^ m) k := fun k => Nat.strong_induction_on k fun k ih hk hccw => by
    have hall : ∀ j, j < k → ¬ CCW (2 ^ m) j := fun j hj => ih j hj (by omega)
    have hpos := fst_eq_tri (2 ^ m) k hall k le_rfl
    have hcw : (state (2 ^ m) k).2 (((state (2 ^ m) k).1 + (k + 1)) % 2 ^ m) = 0 := by
      by_contra hne
      obtain ⟨i, hi, hiq⟩ := visited_of_cnt_pos (2 ^ m) k _ (Nat.pos_of_ne_zero hne)
      rw [fst_eq_tri (2 ^ m) k hall i hi, hpos, Nat.mod_add_mod, ← tri_succ] at hiq
      exact tri_mod_inj m i (k + 1) (by omega) hk hiq
    have hccw' : (state (2 ^ m) k).2 (((state (2 ^ m) k).1 + (2 ^ m - (k + 1) % 2 ^ m)) % 2 ^ m) <
        (state (2 ^ m) k).2 (((state (2 ^ m) k).1 + (k + 1)) % 2 ^ m) := hccw
    rw [hcw] at hccw'; exact Nat.not_lt_zero _ hccw'
  intro k hk
  rcases lt_trichotomy (k + 1) (2 ^ m) with hlt | heq | hgt
  · exact hkey k hlt
  · intro hccw
    have hccw' : (state (2 ^ m) k).2 (((state (2 ^ m) k).1 + (2 ^ m - (k + 1) % 2 ^ m)) % 2 ^ m) <
        (state (2 ^ m) k).2 (((state (2 ^ m) k).1 + (k + 1)) % 2 ^ m) := hccw
    rw [heq, Nat.mod_self, Nat.sub_zero] at hccw'; exact lt_irrefl _ hccw'
  · have hcov : AllVisited (2 ^ m) (2 ^ m - 1) := fun q hq => by
      have hinj : Set.InjOn (fun i => tri i % 2 ^ m) (Finset.range (2 ^ m) : Set ℕ) := fun a ha b hb hab => by
        simp only [Finset.coe_range, Set.mem_Iio] at ha hb; by_contra hne
        rcases lt_or_gt_of_ne hne with h | h <;> [exact tri_mod_inj m a b h hb hab; exact tri_mod_inj m b a h ha hab.symm]
      have heq := Finset.eq_of_subset_of_card_le
        (fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)))
        (Finset.card_image_of_injOn hinj).ge
      have hqm : q ∈ (Finset.range (2 ^ m)).image (fun i => tri i % 2 ^ m) := by rw [heq]; exact Finset.mem_range.mpr hq
      obtain ⟨i, hi, hiq⟩ := by simpa only [Finset.mem_image, Finset.mem_range] using hqm
      have hi' := fst_eq_tri (2 ^ m) (2 ^ m - 1) (fun j hj => hkey j (by omega)) i (by omega)
      rw [← hiq, ← hi']; exact cnt_pos_of_le (2 ^ m) i (2 ^ m - 1) (by omega)
    have : 0 < 2 ^ m := by positivity
    exact absurd hcov (hk (2 ^ m - 1) (by omega))

lemma odd_prime_dir (n p : ℕ) (hn : 0 < n) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n)
    (H : ∀ k, ¬ AllVisited n k → ¬ CCW n k) : False := by
  haveI := Fact.mk hp
  have hn0 : (n : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p n).mpr hpn
  have cast_mod (x : ℕ) : ((x % n : ℕ) : ZMod p) = (x : ZMod p) := by
    conv_rhs => rw [← Nat.mod_add_div x n]
    rw [Nat.cast_add, Nat.cast_mul, hn0, zero_mul, add_zero]
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (show ringChar (ZMod p) ≠ 2 by rw [ZMod.ringChar_zmod_n]; exact hp2)
  have h8 : (8 : ZMod p) ≠ 0 := fun h => by
    have h' : p ∣ 8 := (CharP.cast_eq_zero_iff (ZMod p) p 8).mp (by exact_mod_cast h)
    have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (n := 3) (by simpa using h')
    have := Nat.le_of_dvd (by norm_num) h2; have := hp.two_le; omega
  let r0 : ZMod p := (a - 1) / 8
  have hr0 (j : ℕ) : ((tri j : ℕ) : ZMod p) ≠ r0 := fun hj => ha ⟨2 * (j : ZMod p) + 1, by
    have hnat : tri j * 8 + 1 = (2 * j + 1) * (2 * j + 1) := by
      calc tri j * 8 + 1 = 4 * (2 * tri j) + 1 := by ring
        _ = 4 * (j * (j + 1)) + 1 := by rw [two_mul_tri]
        _ = (2 * j + 1) * (2 * j + 1) := by ring
    have hc := congrArg (Nat.cast : ℕ → ZMod p) hnat; push_cast at hc
    rw [hj, div_mul_cancel₀ _ h8] at hc; linear_combination hc⟩
  have hnot (k : ℕ) (hk : ∀ j, j ≤ k → (state n j).1 = tri j % n) : ¬ AllVisited n k := fun hall => by
    obtain ⟨i, hi, hiq⟩ := visited_of_cnt_pos n k r0.val (hall _ (lt_of_lt_of_le (ZMod.val_lt r0) (Nat.le_of_dvd hn hpn)))
    rw [hk i hi] at hiq; exact hr0 i (by rw [← cast_mod (tri i), hiq, ZMod.natCast_zmod_val])
  have hcw : ∀ K k, k < K → ¬ CCW n k := fun K => by
    induction K with
    | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
    | succ K ih =>
      intro k hk; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
      · exact ih k hk'
      · exact H k (hnot k (fst_eq_tri n k ih))
  have hpos (k : ℕ) : (state n k).1 = tri k % n := fst_eq_tri n k (hcw k) k le_rfl
  have hstep (j : ℕ) : ∃ i, ((tri i : ℕ) : ZMod p) = ((tri j : ℕ) : ZMod p) - 1 := by
    obtain ⟨t, ht⟩ : ∃ t, t = j + 2 * (n * p) + 1 := ⟨_, rfl⟩
    have hnp : 0 < n * p := mul_pos hn hp.pos
    have hnc : ¬ CCW n t := H t (hnot t fun i _ => hpos i)
    have hcwT : ((state n t).1 + (t + 1)) % n = (state n (j + 2)).1 := by
      rw [hpos t, hpos (j + 2), Nat.mod_add_mod, ← tri_succ, show t + 1 = (j + 2) + 2 * (n * p) by omega,
        tri_add_two_mul, mul_assoc, Nat.add_mul_mod_self_left]
    have hc1 : 0 < (state n t).2 (((state n t).1 + (t + 1)) % n) := by rw [hcwT]; exact cnt_pos_of_le n (j + 2) t (by omega)
    have hc2 : 0 < (state n t).2 (((state n t).1 + (n - (t + 1) % n)) % n) := by
      have hnc' : ¬ ((state n t).2 (((state n t).1 + (n - (t + 1) % n)) % n) < (state n t).2 (((state n t).1 + (t + 1)) % n)) := hnc
      omega
    obtain ⟨i, _, hiq⟩ := visited_of_cnt_pos n t _ hc2
    refine ⟨i, ?_⟩; rw [hpos i, hpos t] at hiq
    have h2 := congrArg (Nat.cast : ℕ → ZMod p) hiq
    rw [cast_mod, cast_mod, Nat.cast_add, Nat.cast_sub (le_of_lt (Nat.mod_lt _ hn)), cast_mod, cast_mod, hn0] at h2
    have htri : tri t = tri j + p * (n * (2 * j + 2 * (n * p) + 1)) + t := by rw [ht, tri, tri_add_two_mul]; ring
    have hct : ((tri t : ℕ) : ZMod p) = ((tri j : ℕ) : ZMod p) + (t : ZMod p) := by
      rw [htri, Nat.cast_add, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    rw [h2, hct]; push_cast; ring
  have hall : ∀ s : ℕ, ∃ i, ((tri i : ℕ) : ZMod p) = -((s : ℕ) : ZMod p) := fun s => by
    induction s with
    | zero => exact ⟨0, by simp [tri]⟩
    | succ s ih => obtain ⟨i, hi⟩ := ih; obtain ⟨i', hi'⟩ := hstep i; exact ⟨i', by rw [hi', hi]; push_cast; ring⟩
  obtain ⟨i, hi⟩ := hall (-r0).val; rw [ZMod.natCast_zmod_val, neg_neg] at hi; exact hr0 i hi

end OMA.A329232Proof

open OMA.S_oeis_a329232 OMA.A329232Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a329232.main := fun n hn =>
  ⟨fun H' => by
    have H : ∀ j, ¬ AllVisited n j → ¬ CCW n j := fun j hj =>
      H' j fun i hi hAV => hj fun q hq => lt_of_lt_of_le (hAV q hq) (cnt_mono' n i j q (le_of_lt hi))
    obtain ⟨k, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
    by_cases hu1 : u = 1
    · exact ⟨k, by rw [hu1, mul_one]⟩
    · exfalso
      have hp2 : u.minFac ≠ 2 := fun h2 => by have := Nat.minFac_dvd u; rw [h2] at this; obtain ⟨c, hc⟩ := hu; omega
      exact odd_prime_dir (2 ^ k * u) u.minFac (by omega) (Nat.minFac_prime hu1) hp2 (Dvd.dvd.mul_left (Nat.minFac_dvd u) _) H,
   fun ⟨m, hm⟩ => hm ▸ pow_two_dir_data m⟩

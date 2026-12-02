import OMAStatements.S_oeis_a288712
import Mathlib

namespace OMA.P288712
open OMA.S_oeis_a288712 Filter Topology

def code : List Bool → List ℕ
  | [] => [] | false :: t => 0 :: 0 :: code t | true :: t => 1 :: 0 :: code t

def tau : List Bool → List Bool
  | [] => [] | false :: t => true :: false :: tau t | true :: t => false :: tau t

def T : ℕ → List Bool | 0 => [false] | k + 1 => tau (T k)

lemma w_eq (k : ℕ) : w k = code (T k) := by
  have sc (u : List Bool) : step (code u) = code (tau u) := by
    induction u with
    | nil => rfl
    | cons b t ih =>
      cases b
      · show step (0 :: 0 :: code t) = 1 :: 0 :: 0 :: 0 :: code (tau t); rw [← ih]; rfl
      · show step (1 :: 0 :: code t) = 0 :: 0 :: code (tau t); rw [← ih]; rfl
  induction k with | zero => rfl | succ k ih => show step (w k) = code (tau (T k)); rw [ih, sc]

lemma tau_append (u v : List Bool) : tau (u ++ v) = tau u ++ tau v := by
  induction u with | nil => rfl | cons b t ih => cases b <;> simp [tau, ih]

lemma code_append (u v : List Bool) : code (u ++ v) = code u ++ code v := by
  induction u with | nil => rfl | cons b t ih => cases b <;> simp [code, ih]

lemma count_bool (l : List Bool) : l.count false + l.count true = l.length := by
  induction l with | nil => simp | cons b t ih => cases b <;> simp <;> omega

lemma tau_counts (u : List Bool) : (tau u).count false = u.length ∧ (tau u).count true = u.count false := by
  induction u with | nil => simp [tau] | cons b t ih => cases b <;> simp [tau, ih.1, ih.2]

lemma length_T (k : ℕ) : k + 1 ≤ (T k).length := by
  have htau (u : List Bool) : (tau u).length = u.length + u.count false := by
    have := count_bool (tau u); have := tau_counts u; omega
  have hcf (k : ℕ) : 1 ≤ (T k).count false := by
    cases k with
    | zero => simp [T]
    | succ k =>
      show 1 ≤ (tau (T k)).count false; rw [(tau_counts _).1]
      induction k with
      | zero => simp [T]
      | succ k ih => show 1 ≤ (tau (T k)).length; rw [htau]; omega
  induction k with
  | zero => simp [T]
  | succ k ih => show k + 2 ≤ (tau (T k)).length; rw [htau]; have := hcf k; omega

lemma length_code (u : List Bool) : (code u).length = 2 * u.length := by
  induction u with | nil => rfl | cons b t ih => cases b <;> simp [code, ih] <;> ring

lemma zeros_code (u : List Bool) (N : ℕ) :
    ((code u).take N).count 0 + (u.take ((N + 1) / 2)).count true = min N (2 * u.length) := by
  induction u generalizing N with
  | nil => simp [code]
  | cons b t ih =>
    rcases N with _ | _ | N
    · simp
    · cases b <;> simp [code] <;> omega
    · rw [show (N + 2 + 1) / 2 = (N + 1) / 2 + 1 by omega]; have := ih N
      cases b <;> simp [code, List.take_succ_cons] <;> omega

noncomputable def G (u : List Bool) : ℝ :=
  (1 - Real.sqrt 5) * (u.count false : ℝ) + 2 * (u.count true : ℝ)

lemma inv (k j : ℕ) : -2 ≤ G ((T k).take j) ∧ G ((T k).take j) ≤ 1 + Real.sqrt 5 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs2 : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3 : Real.sqrt 5 < 7 / 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have G_tau (u : List Bool) : G (tau u) = (1 - Real.sqrt 5) / 2 * G u := by
    obtain ⟨h1, h2⟩ := tau_counts u; have h3 := count_bool u
    have e1 : ((tau u).count false : ℝ) = u.count false + u.count true := by rw [h1, ← h3]; push_cast; ring
    simp only [G, e1, h2]; linear_combination (-(u.count false : ℝ) / 2) * hs
  have decomp (V : List Bool) (j : ℕ) :
      ∃ m, (tau V).take j = tau (V.take m) ∨ (tau V).take j = tau (V.take m) ++ [true] := by
    induction V generalizing j with
    | nil => exact ⟨0, Or.inl (by simp [tau])⟩
    | cons b V ih =>
      cases b with
      | false =>
        rcases j with _ | _ | j
        · exact ⟨0, Or.inl (by simp [tau])⟩
        · exact ⟨0, Or.inr (by simp [tau])⟩
        · obtain ⟨m, hm | hm⟩ := ih j <;> exact ⟨m + 1, by simp [tau, hm]⟩
      | true =>
        rcases j with _ | j
        · exact ⟨0, Or.inl (by simp [tau])⟩
        · obtain ⟨m, hm | hm⟩ := ih j <;> exact ⟨m + 1, by simp [tau, hm]⟩
  induction k generalizing j with
  | zero => rcases j with _ | j <;> (simp [T, G]; try constructor) <;> linarith
  | succ k ih =>
    show -2 ≤ G ((tau (T k)).take j) ∧ G ((tau (T k)).take j) ≤ 1 + Real.sqrt 5
    obtain ⟨m, hm⟩ := decomp (T k) j; obtain ⟨hL, hU⟩ := ih m
    have hA := mul_nonneg (show (0 : ℝ) ≤ Real.sqrt 5 - 1 by linarith) (sub_nonneg.mpr hU)
    have hB := mul_nonneg (show (0 : ℝ) ≤ Real.sqrt 5 - 1 by linarith) (show (0 : ℝ) ≤ G ((T k).take m) + 2 by linarith)
    rcases hm with hm | hm
    · rw [hm, G_tau]; constructor <;> nlinarith
    · rw [hm, show ∀ u v, G (u ++ v) = G u + G v from fun u v => by simp only [G, List.count_append]; push_cast; ring,
        G_tau, show G [true] = 2 by simp [G]]; constructor <;> nlinarith

lemma core (n : ℕ) (hn : 1 ≤ n) :
    3 - 2 * Real.sqrt 5 ≤ (Real.sqrt 5 - 1) * n - a n ∧ (Real.sqrt 5 - 1) * n - a n ≤ 3 - Real.sqrt 5 := by
  have hpre : ∀ {i K : ℕ}, i ≤ K → T (2 * i + 1) <+: T (2 * K + 1) := by
    have tp : ∀ k, T k <+: T (k + 2) := fun k => by
      induction k with
      | zero => exact ⟨[true, false], rfl⟩
      | succ k ih => obtain ⟨t, ht⟩ := ih; exact ⟨tau t, by show tau (T k) ++ tau t = tau (T (k + 2)); rw [← tau_append, ht]⟩
    intro i K h; induction K, h using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ K _ ih => exact ih.trans (by simpa [show 2 * K + 1 + 2 = 2 * (K + 1) + 1 by ring] using tp (2 * K + 1))
  have A_eq {i K : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ K) : A288711 i = (w (2 * K + 1)).getD (i - 1) 0 := by
    unfold A288711; rw [w_eq, w_eq]
    obtain ⟨t, ht⟩ := hpre h2
    have hlen : i - 1 < (code (T (2 * i + 1))).length := by rw [length_code]; have := length_T (2 * i + 1); omega
    rw [← ht, code_append]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
  have count_eq (K q : ℕ) (hq : q ≤ K) :
      Nat.count (fun i => 1 ≤ i ∧ A288711 i = 0) (q + 1) = ((w (2 * K + 1)).take q).count 0 := by
    induction q with
    | zero => simp [Nat.count_succ]
    | succ q ih =>
      rw [Nat.count_succ, ih (by omega)]
      have hA := A_eq (i := q + 1) (K := K) (by omega) hq; simp only [Nat.add_sub_cancel] at hA
      have hlen : q < (w (2 * K + 1)).length := by rw [w_eq, length_code]; have := length_T (2 * K + 1); omega
      rw [List.take_add_one, List.count_append, List.getElem?_eq_getElem hlen]
      have hg : (w (2 * K + 1)).getD q 0 = (w (2 * K + 1))[q] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
      by_cases h0 : (w (2 * K + 1))[q] = 0
      · rw [hA, hg, h0]; simp
      · have : A288711 (q + 1) ≠ 0 := by rw [hA, hg]; exact h0
        simp [this, h0]
  have hinf : {i | 1 ≤ i ∧ A288711 i = 0}.Infinite := by
    have code_odd (u : List Bool) (j : ℕ) : (code u).getD (2 * j + 1) 0 = 0 := by
      induction u generalizing j with
      | nil => rfl
      | cons b t ih =>
        cases j with
        | zero => cases b <;> rfl
        | succ j => cases b <;> simp only [code, show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, List.getD_cons_succ] <;> exact ih j
    refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => 2 * j + 2) (fun x y h => by dsimp at h; omega) fun j => ⟨by omega, ?_⟩
    show (w (2 * (2 * j + 2) + 1)).getD (2 * j + 2 - 1) 0 = 0
    rw [w_eq, show 2 * j + 2 - 1 = 2 * j + 1 by omega]; exact code_odd _ j
  set P := Nat.nth (fun i => 1 ≤ i ∧ A288711 i = 0) (n - 1)
  have hPp := Nat.nth_mem_of_infinite hinf (n - 1)
  have hcnt := Nat.count_nth_of_infinite hinf (n - 1)
  have hc1 : Nat.count (fun i => 1 ≤ i ∧ A288711 i = 0) (P + 1) = n := by
    rw [Nat.count_succ, hcnt, if_pos hPp]; omega
  rw [count_eq P P le_rfl, w_eq] at hc1
  set V := T (2 * P + 1); set J := (P + 1) / 2
  have hVlen : 2 * P + 2 ≤ V.length := length_T (2 * P + 1)
  have hz := zeros_code V P; rw [min_eq_left (by omega), hc1] at hz
  have hcb := count_bool (V.take J); rw [List.length_take, min_eq_left (by omega)] at hcb
  obtain ⟨hIlo, hIhi⟩ := inv (2 * P + 1) J
  set b := (V.take J).count true; set c := (V.take J).count false
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs2 : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hPr : (P : ℝ) = n + b := by exact_mod_cast hz.symm
  have hcr : (c : ℝ) + b = J := by exact_mod_cast hcb
  have hJ1 : (P : ℝ) ≤ 2 * J := by exact_mod_cast (by omega : P ≤ 2 * J)
  have hJ2 : 2 * (J : ℝ) ≤ P + 1 := by exact_mod_cast (by omega : 2 * J ≤ P + 1)
  have e : 4 * ((Real.sqrt 5 - 1) * (P - b) - P) = 4 * (Real.sqrt 5 - 2) * (P - 2 * J) - (6 - 2 * Real.sqrt 5) * G (V.take J) := by
    simp only [G]; change 4 * ((Real.sqrt 5 - 1) * (P - b) - P) = 4 * (Real.sqrt 5 - 2) * (P - 2 * J) - (6 - 2 * Real.sqrt 5) * ((1 - Real.sqrt 5) * c + 2 * b)
    linear_combination (6 - 2 * Real.sqrt 5) * (1 - Real.sqrt 5) * hcr + 2 * (J - b) * hs
  have h1 := mul_nonneg (show (0 : ℝ) ≤ Real.sqrt 5 - 2 by linarith) (show (0 : ℝ) ≤ P - 2 * J + 1 by linarith)
  have h2 := mul_nonneg (show (0 : ℝ) ≤ 6 - 2 * Real.sqrt 5 by linarith) (show (0 : ℝ) ≤ 1 + Real.sqrt 5 - G (V.take J) by linarith)
  have h3 := mul_nonneg (show (0 : ℝ) ≤ Real.sqrt 5 - 2 by linarith) (show (0 : ℝ) ≤ 2 * J - P by linarith)
  have h4 := mul_nonneg (show (0 : ℝ) ≤ 6 - 2 * Real.sqrt 5 by linarith) (show (0 : ℝ) ≤ G (V.take J) + 2 by linarith)
  change 3 - 2 * Real.sqrt 5 ≤ (Real.sqrt 5 - 1) * n - P ∧ (Real.sqrt 5 - 1) * n - P ≤ 3 - Real.sqrt 5
  rw [show (n : ℝ) = P - b by linarith]; constructor <;> nlinarith

end OMA.P288712

open OMA.S_oeis_a288712 OMA.P288712 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a288712.main := by
  have hs2 : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3 : Real.sqrt 5 < 7 / 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set s := Real.sqrt 5
  refine ⟨?_, fun n hn => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (3 - s)))
      (by simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (2 * s - 3))) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨-, hU⟩ := core n hn; have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have e : (-1 + s) - (3 - s) / n = ((s - 1) * n - (3 - s)) / n := by field_simp; ring
      rw [e]; exact (div_le_div_iff_of_pos_right hnpos).mpr (by linarith)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨hL, -⟩ := core n hn; have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have e : (-1 + s) + (2 * s - 3) / n = ((s - 1) * n + (2 * s - 3)) / n := by field_simp; ring
      rw [e]; exact (div_le_div_iff_of_pos_right hnpos).mpr (by linarith)
  · obtain ⟨hL, hU⟩ := core n hn; have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have he : (-1 + s) - (a n : ℝ) / n = ((s - 1) * n - a n) / n := by field_simp; ring
    rw [he, lt_div_iff₀ hnpos, div_lt_iff₀ hnpos]
    refine ⟨?_, ?_⟩
    swap
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    by_cases h1 : n = 1
    · subst h1
      have : a 1 < 3 := by exact_mod_cast (by push_cast at hL; linarith : (a 1 : ℝ) < 3)
      have : (a 1 : ℝ) ≤ 2 := by exact_mod_cast (by omega : a 1 ≤ 2)
      push_cast; linarith
    · have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      linarith

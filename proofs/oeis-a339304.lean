import OMAStatements.S_oeis_a339304

namespace OMA.P_a339304
open Finset OMA.S_oeis_a339304

def cp (n d : ℕ) : ℕ := ∑ q : Nat.Partition n, q.parts.count d

lemma cp_rec {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) : cp n d = A000041 (n - d) + cp (n - d) d := by
  classical
  let e := Nat.Partition.partitionWithPartEquiv hd hn
  have h1 : cp n d = ∑ q : {q : Nat.Partition n // d ∈ q.parts}, q.1.parts.count d := by
    unfold cp
    rw [← Finset.sum_subtype (univ.filter fun q : Nat.Partition n => d ∈ q.parts) (by simp) (fun q => q.parts.count d)]
    exact (sum_filter_of_ne fun q _ h => Multiset.count_pos.1 (Nat.pos_of_ne_zero h)).symm
  rw [h1, ← e.symm.sum_comp]
  have h2 : ∑ q : Nat.Partition (n - d), (e.symm q).1.parts.count d = ∑ q : Nat.Partition (n - d), (q.parts.count d + 1) :=
    sum_congr rfl fun q _ => by simp [e]
  rw [h2]; simp [sum_add_distrib, cp, A000041, Nat.add_comm]

lemma cp_div (n d : ℕ) (hd : 0 < d) : cp n d = ∑ t ∈ Icc 1 n, if d ∣ t then A000041 (n - t) else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : d ≤ n
    · rw [cp_rec hd hn, ih (n - d) (by omega)]
      have hsub : ∑ t ∈ Icc 1 n, (if d ∣ t then A000041 (n - t) else 0) =
          ∑ t ∈ Icc d n, if d ∣ t then A000041 (n - t) else 0 :=
        (sum_subset (fun t ht => mem_Icc.2 ⟨by have := (mem_Icc.1 ht).1; omega, (mem_Icc.1 ht).2⟩) fun t ht hnot => by
          have h1 := mem_Icc.1 ht; simp only [mem_Icc] at hnot
          exact if_neg fun h => by have := Nat.le_of_dvd (by omega) h; omega).symm
      rw [hsub]
      have hrhs : ∑ t ∈ Icc d n, (if d ∣ t then A000041 (n - t) else 0) =
          A000041 (n - d) + ∑ k ∈ range (n - d), if d ∣ k + 1 then A000041 (n - d - (k + 1)) else 0 := by
        rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, show n + 1 - d = n - d + 1 by omega, sum_range_succ']
        simp only [add_zero, dvd_refl, ↓reduceIte, Nat.add_comm (A000041 (n - d))]; congr 1
        exact sum_congr rfl fun k _ => by
          rw [show d + (k + 1) = k + 1 + d by omega, show n - (k + 1 + d) = n - d - (k + 1) by omega]
          simp only [Nat.dvd_add_self_right]
      rw [hrhs]; congr 1
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      exact sum_congr rfl fun k _ => by rw [Nat.add_comm 1 k]
    · unfold cp
      rw [sum_eq_zero fun q _ => Multiset.count_eq_zero.2 fun hm => Nat.not_le_of_lt (by omega) (Nat.Partition.le_of_mem_parts hm)]
      exact (sum_eq_zero fun t ht => if_neg fun h => by have := mem_Icc.1 ht; have := Nat.le_of_dvd (by omega) h; omega).symm

lemma tot_conv (n : ℕ) : A006128 n = ∑ t ∈ Icc 1 n, t.divisors.card * A000041 (n - t) := by
  classical
  have h1 : A006128 n = ∑ d ∈ Icc 1 n, cp n d := by
    unfold A006128 cp; rw [sum_comm]
    exact sum_congr rfl fun q _ => (Multiset.sum_count_eq_card fun d hd => mem_Icc.2 ⟨q.parts_pos hd, Nat.Partition.le_of_mem_parts hd⟩).symm
  rw [h1, sum_congr rfl fun d hd => cp_div n d (mem_Icc.1 hd).1, sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [← sum_filter, show (Icc 1 n).filter (fun d => d ∣ t) = t.divisors by
    ext d; simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    have ht' := mem_Icc.1 ht
    exact ⟨fun ⟨_, h⟩ => ⟨h, by omega⟩, fun ⟨h, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans ht'.2⟩, h⟩⟩]
  simp

def f (r : ℕ) : ℕ := if r = 0 then 0 else A000041 (r - 1)

lemma f_mono : Monotone f := monotone_nat_of_le_succ fun r => by
  cases r with
  | zero => simp [f]
  | succ r =>
    classical
    simp only [f, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, A000041]
    have he := Fintype.card_congr (Nat.Partition.partitionWithPartEquiv (n := r + 1) (a := 1) (by omega) (by omega))
    simpa [he] using Fintype.card_le_of_injective (fun q : {q : Nat.Partition (r + 1) // 1 ∈ q.parts} => q.1) Subtype.val_injective

lemma c_iff {j n r : ℕ} (hj : 1 ≤ j) (hjn : j ≤ A000041 n) : c j = r ↔ f r < j ∧ j ≤ f (r + 1) := by
  rw [c, csInf_eq_iff (show ({a | j ≤ A000041 a} : Set ℕ).Nonempty from ⟨n, hjn⟩)]
  simp only [Set.mem_setOf_eq, f, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨?_, h1⟩
    split_ifs with hr
    · omega
    · by_contra hc; have := h2 (r - 1) (by omega); omega
  · rintro ⟨h1, h2⟩; refine ⟨h2, fun a ha => ?_⟩
    by_contra hc; have hr : r ≠ 0 := by omega
    simp only [hr, ↓reduceIte] at h1
    have := f_mono (show a + 1 ≤ r by omega)
    simp only [f, hr, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at this; omega

theorem target (n : ℕ) (hn : 1 ≤ n) : (((row n).sum : ℕ) : ℤ) = A138137 n := by
  classical
  have hrow : (row n).sum = ∑ t ∈ Icc 1 n, t.divisors.card * (f (n - t + 1) - f (n - t)) := by
    change (((rowA336811 n : Multiset ℕ).map fun t => t.divisors.card).sum) = _
    have hm : (rowA336811 n : Multiset ℕ) = (Icc 1 (A000041 (n - 1))).val.map fun j => n - c j := by
      rw [Nat.Icc_eq_range']; simp only [Nat.add_sub_cancel, List.range'_eq_map_range, Multiset.map_coe, List.map_map, Function.comp_apply, rowA336811]
      apply congrArg (fun l : List ℕ => (l : Multiset ℕ))
      exact List.map_congr_left fun i _ => by rw [show i + 1 = 1 + i by omega]; rfl
    rw [hm, sum_multiset_map_count]; simp only [nsmul_eq_mul]
    rw [sum_subset (s₂ := Icc 1 n) (fun t ht => by
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 ht)
      have hj' := mem_Icc.1 (show j ∈ Icc 1 (A000041 (n - 1)) from hj)
      have hb : c j ≤ n - 1 := csInf_le' hj'.2
      exact mem_Icc.2 ⟨by omega, by omega⟩) (fun t _ htm => by rw [Multiset.mem_toFinset] at htm; simp [Multiset.count_eq_zero.2 htm])]
    refine sum_congr rfl fun t ht => ?_
    rw [Nat.mul_comm]; congr 1
    rw [Multiset.count_map]
    change ((Icc 1 (A000041 (n - 1))).filter fun j => t = n - c j).card = _
    have ht' := mem_Icc.1 ht
    have hfilt : (Icc 1 (A000041 (n - 1))).filter (fun j => t = n - c j) = Ioc (f (n - t)) (f (n - t + 1)) := by
      ext j; simp only [mem_filter, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨⟨hj1, hjn⟩, he⟩
        have hb : c j ≤ n - 1 := csInf_le' hjn
        exact (c_iff hj1 hjn).1 (by omega)
      · rintro ⟨h1, h2⟩
        have hfn : f n = A000041 (n - 1) := by simp [f, show n ≠ 0 by omega]
        have hjn : j ≤ A000041 (n - 1) := by have := f_mono (show n - t + 1 ≤ n by omega); omega
        have hc := (c_iff (by omega) hjn).2 ⟨h1, h2⟩
        exact ⟨⟨by omega, hjn⟩, by omega⟩
    rw [hfilt, Nat.card_Ioc]
  have hsum : (∑ t ∈ Icc 1 n, t.divisors.card * (f (n - t + 1) - f (n - t))) +
      (∑ t ∈ Icc 1 (n - 1), t.divisors.card * f (n - t)) = ∑ t ∈ Icc 1 n, t.divisors.card * f (n - t + 1) := by
    rw [sum_subset (s₁ := Icc 1 (n - 1)) (s₂ := Icc 1 n) (fun t ht => mem_Icc.2 ⟨(mem_Icc.1 ht).1, by have := (mem_Icc.1 ht).2; omega⟩)
      (fun t ht hnot => by have := mem_Icc.1 ht; simp only [mem_Icc] at hnot; rw [show t = n by omega, Nat.sub_self]; simp [f])]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun t _ => by rw [← Nat.mul_add, Nat.sub_add_cancel (f_mono (by omega))]
  have hnew : A006128 n = ∑ t ∈ Icc 1 n, t.divisors.card * f (n - t + 1) := by
    rw [tot_conv]; exact sum_congr rfl fun t _ => by simp [f]
  have hprev : A006128 (n - 1) = ∑ t ∈ Icc 1 (n - 1), t.divisors.card * f (n - t) := by
    rw [tot_conv]; exact sum_congr rfl fun t ht => by
      have := (mem_Icc.1 ht).2
      simp only [f, show n - t ≠ 0 by omega, ↓reduceIte, show n - t - 1 = n - 1 - t by omega]
  rw [← hrow, ← hprev, ← hnew] at hsum; unfold A138137; omega

end OMA.P_a339304

theorem OMA.solution : type_of% @OMA.S_oeis_a339304.main := OMA.P_a339304.target

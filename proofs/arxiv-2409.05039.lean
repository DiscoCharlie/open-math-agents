import OMAStatements.S_arxiv_2409_05039
import Mathlib

namespace OMA.P_arxiv_2409_05039
open Finset OMA.S_arxiv_2409_05039
variable {n : ℕ}

lemma reach_mono {D D' : Digraph (Fin n)} (h : ∀ x y, D.Adj x y → D'.Adj x y) :
    ∀ m x y, ReachIn D m x y → ReachIn D' m x y
  | 0, _, _, hxy => hxy
  | m + 1, x, y, ⟨z, hz, hzy⟩ => ⟨z, reach_mono h m x z hz, h z y hzy⟩

lemma reach_append {D : Digraph (Fin n)} : ∀ m₂ m₁ x y z, ReachIn D m₁ x y → ReachIn D m₂ y z → ReachIn D (m₁ + m₂) x z
  | 0, _, _, _, _, h1, h2 => by cases h2; simpa using h1
  | m₂ + 1, m₁, x, y, _, h1, ⟨w, hw, hwz⟩ => ⟨w, reach_append m₂ m₁ x y w h1 hw, hwz⟩

lemma reach_first {D : Digraph (Fin n)} : ∀ m x y, ReachIn D (m + 1) x y → ∃ w, D.Adj x w ∧ ReachIn D m w y
  | 0, _, y, ⟨_, hz, hzy⟩ => by cases hz; exact ⟨y, hzy, rfl⟩
  | m + 1, x, y, ⟨z, hz, hzy⟩ => let ⟨w, hxw, hw⟩ := reach_first m x z hz; ⟨w, hxw, z, hw, hzy⟩

lemma kernel_exists (E : Digraph (Fin n)) (key : Fin n → ℤ) (hkey : ∀ x y, E.Adj x y → key x < key y) (X : Finset (Fin n)) :
    ∃ Y ⊆ X, (∀ y ∈ Y, ∀ y' ∈ Y, ¬ E.Adj y y') ∧ ∀ x ∈ X, x ∈ Y ∨ ∃ y ∈ Y, E.Adj y x := by
  classical
  induction X using Finset.strongInduction with
  | H X ih =>
    rcases X.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, empty_subset _, by simp, by simp⟩
    · obtain ⟨s, hsX, hsmin⟩ := X.exists_min_image key hne
      set X' := X.filter fun x => x ≠ s ∧ ¬ E.Adj s x
      obtain ⟨Y', hY'X', hY'st, hY'cov⟩ := ih X' (filter_ssubset.2 ⟨s, hsX, by simp⟩)
      have hY'X : Y' ⊆ X := hY'X'.trans (filter_subset _ _)
      refine ⟨insert s Y', insert_subset hsX hY'X, fun y hy y' hy' hadj => ?_, fun x hx => ?_⟩
      · rcases mem_insert.1 hy with rfl | hy1 <;> rcases mem_insert.1 hy' with rfl | hy2
        · exact lt_irrefl _ (hkey _ _ hadj)
        · exact (mem_filter.1 (hY'X' hy2)).2.2 hadj
        · exact absurd (hkey _ _ hadj) (not_lt.2 (hsmin y (hY'X hy1)))
        · exact hY'st y hy1 y' hy2 hadj
      · by_cases hxs : x = s; · exact Or.inl (hxs ▸ mem_insert_self _ _)
        by_cases hsx : E.Adj s x; · exact Or.inr ⟨s, mem_insert_self _ _, hsx⟩
        rcases hY'cov x (mem_filter.2 ⟨hx, hxs, hsx⟩) with h | ⟨y, hy, hyx⟩
        · exact Or.inl (mem_insert_of_mem h)
        · exact Or.inr ⟨y, mem_insert_of_mem hy, hyx⟩

lemma cls {K t c : ℕ} (hK : 0 < K) (hc : c < K) : (t + c) % K = 0 ↔ (K - t % K) % K = c := by
  have hρ := Nat.mod_lt t hK
  rw [Nat.add_mod, Nat.mod_eq_of_lt hc]
  rcases Nat.lt_or_ge (t % K + c) K with h | h
  · rw [Nat.mod_eq_of_lt h]
    refine ⟨fun h0 => by rw [show t % K = 0 by omega, Nat.sub_zero, Nat.mod_self]; omega, fun h1 => ?_⟩
    by_cases h0 : t % K = 0 <;> [rw [h0, Nat.sub_zero, Nat.mod_self] at h1; rw [Nat.mod_eq_of_lt (by omega)] at h1] <;> omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    refine ⟨fun h0 => by rw [Nat.mod_eq_of_lt (by omega)]; omega, fun h1 => ?_⟩
    by_cases h0 : t % K = 0 <;> [rw [h0, Nat.sub_zero, Nat.mod_self] at h1; rw [Nat.mod_eq_of_lt (by omega)] at h1] <;> omega

end OMA.P_arxiv_2409_05039

open OMA.P_arxiv_2409_05039 OMA.S_arxiv_2409_05039 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_05039.main := by
  intro n k hk hn G hloop ⟨r, hr⟩
  classical
  set K := k - 1; have hK : 0 < K := by omega
  let d : Fin n → ℕ := fun v => Nat.find (hr v)
  have hd_spec (v) : ReachIn G (d v) r v := Nat.find_spec (hr v)
  have hd_min (v m) (h : ReachIn G m r v) : d v ≤ m := Nat.find_min' _ h
  have hd_r : d r = 0 := Nat.le_zero.1 (hd_min r 0 rfl)
  have hd_zero (v) (hv : d v = 0) : v = r := by have := hd_spec v; rw [hv] at this; exact this.symm
  have hd_edge (u v) (h : G.Adj u v) : d v ≤ d u + 1 := hd_min v (d u + 1) ⟨u, hd_spec u, h⟩
  let key : Fin n → ℤ := fun v => ((d v * n + v.1 : ℕ) : ℤ)
  have hkey_lt (u v) (h : d u + 1 = d v) : key u < key v := by
    simp only [key]; have := u.2; have : d v * n = d u * n + n := (by rw [← h, Nat.succ_mul]); omega
  have hkey_ne (u v) (huv : u ≠ v) : key u ≠ key v := fun h => by
    simp only [key, Nat.cast_inj] at h
    have h' : (d u * n + u.1) % n = (d v * n + v.1) % n := congrArg (· % n) h
    rw [Nat.mul_add_mod_of_lt u.2, Nat.mul_add_mod_of_lt v.2] at h'; exact huv (Fin.ext h')
  let A : Digraph (Fin n) := ⟨fun u v => G.Adj u v ∧ key u < key v⟩
  let B : Digraph (Fin n) := ⟨fun u v => G.Adj u v ∧ key v < key u⟩
  have hAG : ∀ x y, A.Adj x y → G.Adj x y := fun _ _ h => h.1
  have hBG : ∀ x y, B.Adj x y → G.Adj x y := fun _ _ h => h.1
  let X (c : ℕ) : Finset (Fin n) := univ.filter fun v => v = r ∨ (d v + c) % K = 0
  have hcover (c) (hc : c < K) : ∀ t v, d v = t → ∃ x ∈ X c, ∃ m ≤ (t + c) % K, ReachIn A m x v := fun t => by
    induction t with
    | zero => intro v hv; rw [hd_zero v hv]; exact ⟨r, mem_filter.2 ⟨mem_univ _, Or.inl rfl⟩, 0, Nat.zero_le _, rfl⟩
    | succ t ih =>
      intro v hv
      by_cases h0 : (t + 1 + c) % K = 0
      · exact ⟨v, mem_filter.2 ⟨mem_univ _, Or.inr (hv ▸ h0)⟩, 0, Nat.zero_le _, rfl⟩
      · have hspec := hd_spec v; rw [hv] at hspec; obtain ⟨u, hu, huv⟩ := hspec
        have hdu : d u = t := by have := hd_min u t hu; have := hd_edge u v huv; omega
        obtain ⟨x, hx, m, hm, hw⟩ := ih u hdu
        refine ⟨x, hx, m + 1, ?_, reach_append 1 m x u v hw ⟨u, rfl, huv, hkey_lt u v (by omega)⟩⟩
        have h1 := Nat.mod_add_div (t + c) K; have h2 := Nat.mod_lt (t + c) hK
        rcases Nat.lt_or_ge ((t + c) % K + 1) K with h3 | h3
        · rw [show t + 1 + c = ((t + c) % K + 1) + K * ((t + c) / K) by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]; omega
        · exact absurd (by rw [show t + 1 + c = K * ((t + c) / K + 1) by rw [Nat.mul_succ]; omega, Nat.mul_mod_right]) h0
  have hZ (c) (hc : c < K) : ∃ Z : Finset (Fin n), IsKKernel G k Z ∧ Z.card ≤ (X c).card ∧
      (c = (K - 1 % K) % K → Z.card + 1 ≤ (X c).card) := by
    obtain ⟨Y, hYX, hYst, hYcov⟩ := kernel_exists A key (fun _ _ h => h.2) (X c)
    obtain ⟨Z, hZY, hZst, hZcov⟩ := kernel_exists B (fun v => -key v) (fun _ _ h => by simp only [neg_lt_neg_iff]; exact h.2) Y
    refine ⟨Z, ⟨fun z hz z' hz' hadj => ?_, fun v => ?_⟩, (card_le_card hZY).trans (card_le_card hYX), fun hc1 => ?_⟩
    · rcases lt_or_gt_of_ne (hkey_ne z z' fun h => hloop z (h ▸ hadj)) with h | h
      · exact hYst z (hZY hz) z' (hZY hz') ⟨hadj, h⟩
      · exact hZst z hz z' hz' ⟨hadj, h⟩
    · obtain ⟨x, hx, m, hm, hw⟩ := hcover c hc (d v) v rfl
      have hmK : m ≤ K - 1 := by have := Nat.mod_lt (d v + c) hK; omega
      obtain ⟨y, hy, m₁, hm₁, hw₁⟩ : ∃ y ∈ Y, ∃ m₁ ≤ K, ReachIn A m₁ y v := by
        rcases hYcov x hx with h | ⟨y, hy, hyx⟩
        · exact ⟨x, h, m, by omega, hw⟩
        · exact ⟨y, hy, 1 + m, by omega, reach_append m 1 y x v ⟨y, rfl, hyx⟩ hw⟩
      rcases hZcov y hy with h | ⟨z, hz, hzy⟩
      · exact ⟨y, h, m₁, by omega, reach_mono hAG m₁ y v hw₁⟩
      · exact ⟨z, hz, 1 + m₁, by omega, reach_append m₁ 1 z y v ⟨z, rfl, hBG z y hzy⟩ (reach_mono hAG m₁ y v hw₁)⟩
    · obtain ⟨v0, hv0⟩ : ∃ v0 : Fin n, v0 ≠ r := by
        by_contra h; push Not at h
        have : (univ : Finset (Fin n)).card ≤ 1 := card_le_one.2 fun a _ b _ => (h a).trans (h b).symm; simp at this; omega
      obtain ⟨t, ht⟩ : ∃ t, d v0 = t + 1 := ⟨d v0 - 1, by have : d v0 ≠ 0 := fun h => hv0 (hd_zero v0 h); omega⟩
      have hw0 := hd_spec v0; rw [ht] at hw0; obtain ⟨w, hrw, -⟩ := reach_first t r v0 hw0
      have hdw : d w = 1 := by have := hd_edge r w hrw; have : d w ≠ 0 := fun h => hloop r (hd_zero w h ▸ hrw); omega
      have hYne : Y ≠ X c := fun h => hYst r (h ▸ mem_filter.2 ⟨mem_univ _, Or.inl rfl⟩)
        w (h ▸ mem_filter.2 ⟨mem_univ _, Or.inr (hdw ▸ (cls hK hc).2 hc1.symm)⟩) ⟨hrw, hkey_lt r w (by omega)⟩
      have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hYX, hYne⟩); have := card_le_card hZY; omega
  choose! Z hZk hZle hZ1 using hZ
  let s (c : ℕ) := ((univ.erase r).filter fun v => (d v + c) % K = 0).card
  have hXc (c) : (X c).card = s c + 1 := by
    have e : X c = insert r ((univ.erase r).filter fun v => (d v + c) % K = 0) := by
      ext v; simp only [X, mem_filter, mem_univ, true_and, mem_insert, mem_erase, and_true]
      exact ⟨fun h => h.elim Or.inl fun h => if hv : v = r then Or.inl hv else Or.inr ⟨hv, h⟩, fun h => h.elim Or.inl fun h => Or.inr h.2⟩
    rw [e, card_insert_of_notMem (by simp)]
  have hsum : ∑ c ∈ range K, s c = n - 1 := by
    have h := card_eq_sum_card_fiberwise (s := univ.erase r) (t := range K) (f := fun v => (K - d v % K) % K) fun _ _ => mem_range.2 (Nat.mod_lt _ hK)
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h; rw [h]
    exact sum_congr rfl fun c hc => congrArg card (by ext v; simp only [mem_filter, cls hK (mem_range.1 hc)])
  set c1 := (K - 1 % K) % K; have hc1 : c1 < K := Nat.mod_lt _ hK
  have ⟨c, hc, hcb⟩ : ∃ c < K, K * (Z c).card ≤ n - 2 + K := by
    by_contra hcon; push Not at hcon
    have hle : ∀ c ∈ range K, (if c = c1 then n - 1 + K else n - 1) ≤ K * s c := fun c hc => by
      have hcK := mem_range.1 hc; have := hcon c hcK; have h2 := hZle c hcK; rw [hXc] at h2
      split_ifs with hcc
      · have h3 := hZ1 c hcK hcc; rw [hXc] at h3
        have : K * ((Z c).card + 1) ≤ K * (s c + 1) := Nat.mul_le_mul_left _ (by omega); rw [Nat.mul_add, Nat.mul_add] at this; omega
      · have : K * (Z c).card ≤ K * (s c + 1) := Nat.mul_le_mul_left _ h2; rw [Nat.mul_add] at this; omega
    have hs1 := sum_le_sum hle
    rw [← mul_sum, hsum, sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hs1
    have hf1 : (filter (fun c => c = c1) (range K)).card = 1 := by rw [filter_eq' (range K) c1, if_pos (mem_range.2 hc1), card_singleton]
    have hf2 : (filter (fun c => ¬ c = c1) (range K)).card = K - 1 := by
      have := card_filter_add_card_filter_not (s := range K) (fun c => c = c1); rw [hf1, card_range] at this; omega
    rw [hf1, hf2] at hs1
    have : K * (n - 1) = (K - 1) * (n - 1) + (n - 1) := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hK); rw [hj, Nat.succ_sub_one, Nat.succ_mul]
    omega
  refine ⟨Z c, hZk c hc, ?_⟩
  rw [show ((k : ℚ) - 1) = (K : ℚ) by rw [Nat.cast_sub (by omega)]; simp, ← sub_le_iff_le_add', le_div_iff₀ (by exact_mod_cast hK)]
  have hcbq : (K : ℚ) * (Z c).card ≤ ((n - 2 : ℕ) : ℚ) + K := by exact_mod_cast hcb
  rw [show ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 by rw [Nat.cast_sub (by omega)]; simp] at hcbq; linarith

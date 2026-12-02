import OMAStatements.S_mo_447391

namespace OMA.P_mo_447391
noncomputable section
open OMA.S_mo_447391 Set
open scoped NNReal

def cmap (u : Fin 2 → ℝ → ℝ) (x : Plane) : Plane := WithLp.toLp 2 fun i => u i (x i)

lemma cmap_lip {K : ℝ≥0} (u : Fin 2 → ℝ → ℝ) (hu : ∀ i, LipschitzWith K (u i)) : LipschitzWith K (cmap u) :=
  LipschitzWith.of_dist_le_mul fun x y => le_of_sq_le_sq (by
    rw [mul_pow, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      change dist (u i (x i)) (u i (y i)) ^ 2 ≤ (K : ℝ) ^ 2 * dist (x i) (y i) ^ 2
      rw [← mul_pow]; exact pow_le_pow_left₀ dist_nonneg ((hu i).dist_le_mul _ _) _) (mul_nonneg K.coe_nonneg dist_nonneg)

def sq (t : ℝ) : Set Plane := {x | ∀ i, x i ∈ Icc t (t + 1)}
def clip (t x : ℝ) : ℝ := min (t + 1) (max t x)
def qtr (t : ℝ) (b : Fin 2 → Bool) : Plane → Plane := cmap fun i x => (clip t x + t + if b i then 1 else 0) / 2
def qtrs (t : ℝ) : Family := range (qtr t)

lemma qtrs_ifs (t : ℝ) : FiniteIFS (qtrs t) := ⟨finite_range _, fun _ ⟨b, hb⟩ => hb ▸ ⟨1 / 2, by norm_num, cmap_lip _ fun i =>
  LipschitzWith.of_dist_le_mul fun x y => by
    have h : |clip t x - clip t y| ≤ |x - y| := by
      have := (show LipschitzWith 1 (clip t) by change LipschitzWith 1 (fun u : ℝ => min (t + 1) (max t u)); simpa only [id_eq] using (LipschitzWith.id.const_max t).const_min (t + 1)).dist_le_mul x y
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using this
    simp only [Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [show (clip t x + t + if b i then 1 else 0) / 2 - (clip t y + t + if b i then 1 else 0) / 2 = (clip t x - clip t y) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith⟩⟩

lemma qtrs_stage (t : ℝ) {X : Set Plane} (hXZ : sq t ⊆ X) : stage (qtrs t) X = sq t := by
  ext y; constructor
  · rintro ⟨_, ⟨b, rfl⟩, x, _, rfl⟩ i
    have hl : t ≤ clip t (x i) := le_min (by linarith) (le_max_left ..)
    have hu : clip t (x i) ≤ t + 1 := min_le_left ..
    change t ≤ (clip t (x i) + t + if b i then 1 else 0) / 2 ∧ (clip t (x i) + t + if b i then 1 else 0) / 2 ≤ t + 1
    split <;> constructor <;> linarith
  · intro hy
    let b (i : Fin 2) : Bool := decide (t + 1 / 2 < y i)
    let x : Plane := WithLp.toLp 2 fun i => 2 * y i - t - if b i then 1 else 0
    have hx : x ∈ sq t := fun i => by
      obtain ⟨hl, hu⟩ := hy i
      change t ≤ 2 * y i - t - (if b i then 1 else 0) ∧ 2 * y i - t - (if b i then 1 else 0) ≤ t + 1
      by_cases h : t + 1 / 2 < y i
      · rw [if_pos (decide_eq_true h)]; constructor <;> linarith
      · rw [if_neg (fun ht => h (of_decide_eq_true ht))]; constructor <;> linarith
    refine ⟨qtr t b, ⟨b, rfl⟩, x, hXZ hx, ?_⟩
    ext i; change (clip t (x i) + t + if b i then 1 else 0) / 2 = y i
    rw [show clip t (x i) = x i by rw [clip, max_eq_right (hx i).1, min_eq_right (hx i).2]]
    change (2 * y i - t - (if b i then 1 else 0) + t + if b i then 1 else 0) / 2 = y i; ring

lemma sq_comp (t : ℝ) : IsCompact (sq t) := by
  have heq : sq t = (WithLp.toLp 2) '' (Set.univ.pi fun _ : Fin 2 => Icc t (t + 1)) := by
    ext x; exact ⟨fun hx => ⟨WithLp.ofLp x, fun i _ => hx i, rfl⟩, fun ⟨_, hy, h⟩ => h ▸ fun i => hy i (mem_univ _)⟩
  rw [heq]; exact (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

lemma sq_attr (t : ℝ) : Attractor (sq t) :=
  ⟨sq_comp t, ⟨WithLp.toLp 2 fun _ => t, fun _ => ⟨le_rfl, by change t ≤ t + 1; linarith⟩,
    WithLp.toLp 2 fun _ => t + 1, fun _ => ⟨by change t ≤ t + 1; linarith, le_rfl⟩, fun heq => by
      have h : t = t + 1 := congrArg (fun x : Plane => x (0 : Fin 2)) heq; linarith⟩,
   qtrs t, qtrs_ifs t, qtrs_stage t Subset.rfl⟩

lemma far_sq {A : Set Plane} (hA : Attractor A) : ∃ T : ℝ, ∀ t > T, Complement A (sq t) := by
  obtain ⟨hc, hn, F, hF, hinv⟩ := hA; obtain ⟨a, ha⟩ := hn.nonempty; obtain ⟨R, hR, hb⟩ := hc.isBounded.exists_pos_norm_le
  have hco (x : Plane) (hx : x ∈ A) (i : Fin 2) : |x i| ≤ R := (PiLp.norm_apply_le x i).trans (hb x hx)
  refine ⟨3 * R, fun t ht => ?_⟩
  let r : Plane → Plane := cmap fun i u => min u (max (a i) (2 * R - u))
  have hrlip : LipschitzWith 1 r := cmap_lip _ fun i => by
    have h : LipschitzWith 1 (fun u : ℝ => 2 * R - u) := LipschitzWith.of_dist_le_mul fun u v => by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, show 2 * R - u - (2 * R - v) = -(u - v) by ring, abs_neg]; rfl
    simpa only [max_self, id_eq] using LipschitzWith.id.min (h.const_max (a i))
  have hfix (x : Plane) (hx : x ∈ A) : r x = x := by
    ext i; change min (x i) (max (a i) (2 * R - x i)) = x i
    exact min_eq_left ((by linarith [(abs_le.1 (hco x hx i)).2] : x i ≤ 2 * R - x i).trans (le_max_right ..))
  have himA : r '' A = A := by ext y; exact ⟨by rintro ⟨x, hx, rfl⟩; simpa only [hfix x hx] using hx, fun hy => ⟨y, hy, hfix y hy⟩⟩
  have himU : r '' (A ∪ sq t) = A := by
    rw [image_union, himA, union_eq_left]; rintro _ ⟨z, hz, rfl⟩
    have hrz : r z = a := by
      ext i; change min (z i) (max (a i) (2 * R - z i)) = a i
      obtain ⟨hl, hu⟩ := abs_le.1 (hco a ha i); have := ht.le.trans (hz i).1
      rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    rwa [hrz]
  have fstage {X : Set Plane} (hr : r '' X = A) : stage ((fun f => f ∘ r) '' F) X = A := by
    rw [← hinv]; ext y; constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, x, hx, rfl⟩; exact ⟨f, hf, r x, hr ▸ mem_image_of_mem _ hx, rfl⟩
    · rintro ⟨f, hf, u, hu, rfl⟩; obtain ⟨x, hx, rfl⟩ := hr ▸ hu; exact ⟨f ∘ r, ⟨f, hf, rfl⟩, x, hx, rfl⟩
  have hdis : A ∩ sq t = ∅ := eq_empty_iff_forall_notMem.2 fun x ⟨hx, hz⟩ => by
    have := (abs_le.1 (hco x hx 0)).2; have := (hz (0 : Fin 2)).1; linarith
  have hint : (interior (sq t)).Nonempty := by
    let U : Set Plane := ⋂ i : Fin 2, {x : Plane | x i ∈ Ioo t (t + 1)}
    exact ⟨WithLp.toLp 2 fun _ => t + 1 / 2, interior_maximal (t := U) (fun _ hx i => Ioo_subset_Icc_self ((mem_iInter.1 hx) i))
      (isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i))
      (mem_iInter.2 fun _ => ⟨by change t < t + 1 / 2; linarith, by change t + 1 / 2 < t + 1; linarith⟩)⟩
  refine ⟨(fun f => f ∘ r) '' F, qtrs t,
    ⟨hF.1.image _, fun _ ⟨f, hf, h⟩ => h ▸ let ⟨K, hK, hfK⟩ := hF.2 f hf; ⟨K, hK, by simpa only [mul_one] using hfK.comp hrlip⟩⟩,
    qtrs_ifs t, fstage himA, qtrs_stage t Subset.rfl, A ∪ sq t, hc.union (sq_comp t),
    hint.mono (interior_mono subset_union_right), by rw [fstage himU, qtrs_stage t subset_union_right],
    by rw [fstage himU, qtrs_stage t subset_union_right, hdis, interior_empty]⟩

lemma comp_symm {A B : Set Plane} (h : Complement A B) : Complement B A := by
  obtain ⟨F, G, hF, hG, hA, hB, X, hX, hU, hcov, hint⟩ := h
  exact ⟨G, F, hG, hF, hB, hA, X, hX, hU, union_comm .. ▸ hcov, inter_comm .. ▸ hint⟩

lemma both_chains (A B : Fractal) : Chain A 2 B ∧ Chain A 3 B := by
  obtain ⟨a, ha⟩ := far_sq A.prop; obtain ⟨b, hb⟩ := far_sq B.prop; obtain ⟨t, ht⟩ := exists_gt (max a b)
  have htA := (le_max_left a b).trans_lt ht; have htB := (le_max_right a b).trans_lt ht
  obtain ⟨u, hu⟩ := far_sq (sq_attr t); obtain ⟨s, hs⟩ := exists_gt (max u b)
  have h1 : Chain A 1 ⟨sq t, sq_attr t⟩ := Chain.step Chain.start (ha t htA)
  have h2 : Chain A 2 ⟨sq s, sq_attr s⟩ := Chain.step h1 (hu s ((le_max_left u b).trans_lt hs))
  exact ⟨Chain.step h1 (comp_symm (hb t htB)), Chain.step h2 (comp_symm (hb s ((le_max_right u b).trans_lt hs)))⟩

end
end OMA.P_mo_447391

open Set OMA.S_mo_447391 OMA.P_mo_447391 in
theorem OMA.solution : type_of% @OMA.S_mo_447391.main :=
  ⟨by ext S; constructor
      · rintro ⟨A, rfl⟩; exact mem_singleton_iff.2 (eq_univ_of_forall fun B => ⟨1, (both_chains A B).2⟩)
      · rintro (rfl : S = univ); exact ⟨⟨sq 0, sq_attr 0⟩, eq_univ_of_forall fun B => ⟨1, (both_chains _ B).2⟩⟩,
   both_chains⟩

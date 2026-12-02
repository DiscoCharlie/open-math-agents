import OMAStatements.S_oeis_a235882

namespace OMA.P_a235882
open OMA.S_oeis_a235882 PowerSeries Finset

abbrev Row := Fin 7 → Fin 3
abbrev Bits := Bool × Bool
def P (p q r s : Fin 3) : Prop := medEq p.1 q.1 r.1 s.1 = true
instance (p q r s : Fin 3) : Decidable (P p q r s) := by unfold P; infer_instance
def rowOK (r s : Row) : Prop := ∀ j j' : Fin 7, j'.1 = j.1 + 1 → P (r j) (r j') (s j) (s j')
instance : DecidableRel rowOK := fun _ _ => by unfold rowOK; infer_instance
def Valid {m : ℕ} (x : Fin m → Row) : Prop := ∀ i i' : Fin m, i'.1 = i.1 + 1 → rowOK (x i) (x i')
instance {m : ℕ} : DecidablePred (@Valid m) := fun _ => by unfold Valid; infer_instance
def W (n : ℕ) (r : Row) : ℕ := ∑ y : Fin n → Row, if Valid (Fin.cons r y) then 1 else 0

lemma valid_cons {n : ℕ} (r : Row) (g : Fin (n + 1) → Row) : Valid (Fin.cons r g : Fin (n + 2) → Row) ↔ rowOK r (g 0) ∧ Valid g :=
  ⟨fun h => ⟨by simpa using h 0 1 (by simp), fun i j hij => by simpa using h i.succ j.succ (by simp [hij])⟩,
   fun ⟨h0, hg⟩ i j hij => by
     induction i using Fin.cases with
     | zero => induction j using Fin.cases with
       | zero => simp at hij
       | succ j => rw [show j = 0 by ext; simp at hij; omega]; simpa using h0
     | succ i => induction j using Fin.cases with
       | zero => simp at hij
       | succ j => exact hg i j (by simp at hij; omega)⟩

def xor2 (u v : Bits) : Bits := (u.1 != v.1, u.2 != v.2)
def pack (c : Fin 3) : Bits := (c == 1, c == 2)
def missing : Bits := (true, true)
def unpack (v : Bits) : Fin 3 := if v.1 then 1 else if v.2 then 2 else 0

lemma xor_r (u v : Bits) : xor2 (xor2 u v) v = u := (by decide : ∀ u v, xor2 (xor2 u v) v = u) u v
lemma xor_l (u v : Bits) : xor2 u (xor2 u v) = v := (by decide : ∀ u v, xor2 u (xor2 u v) = v) u v
lemma pack_inj : Function.Injective pack := by decide
lemma pack_ne (c : Fin 3) : pack c ≠ missing := (by decide : ∀ c, pack c ≠ missing) c
lemma pack_unpack (v : Bits) (h : v ≠ missing) : pack (unpack v) = v := (by decide : ∀ v, v ≠ missing → pack (unpack v) = v) v h
lemma block_iff (p q r s : Fin 3) : P p q r s ↔ xor2 (pack r) (pack p) = xor2 (pack s) (pack q) :=
  (by decide : ∀ p q r s, P p q r s ↔ xor2 (pack r) (pack p) = xor2 (pack s) (pack q)) p q r s
lemma xor_inj (v : Bits) : Function.Injective (xor2 v) := fun _ _ h => by simpa only [xor_l] using congrArg (xor2 v) h

lemma row_const (r s : Row) : rowOK r s ↔ ∀ j, xor2 (pack (s j)) (pack (r j)) = xor2 (pack (s 0)) (pack (r 0)) :=
  ⟨fun h j => by
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih => exact ((block_iff _ _ _ _).1 (h i.castSucc i.succ rfl)).symm.trans ih,
   fun h j j' _ => (block_iff _ _ _ _).2 ((h j).trans (h j').symm)⟩

def used (r : Row) : Finset Bits := univ.image fun j : Fin 7 => pack (r j)
def offsets (r : Row) : Finset Bits := univ \ (univ.image fun j : Fin 7 => xor2 missing (pack (r j)))
def shift (r : Row) (v : Bits) : Row := fun j => unpack (xor2 v (pack (r j)))
def succs (r : Row) : Finset Row := univ.filter (rowOK r)
def colors (r : Row) : Finset (Fin 3) := univ.image r

lemma mem_off {r : Row} {v : Bits} : v ∈ offsets r ↔ ∀ j, xor2 v (pack (r j)) ≠ missing := by
  simp only [offsets, mem_sdiff, mem_univ, true_and, mem_image, not_exists]
  exact forall_congr' fun j => ⟨fun h he => h (by simpa only [xor_r] using (congrArg (fun u => xor2 u (pack (r j))) he).symm),
    fun h he => h (by simpa only [xor_r] using (congrArg (fun u => xor2 u (pack (r j))) he).symm)⟩

lemma pack_shift {r : Row} {v : Bits} (hv : v ∈ offsets r) (j : Fin 7) : pack (shift r v j) = xor2 v (pack (r j)) :=
  pack_unpack _ (mem_off.1 hv j)

lemma succs_img (r : Row) : succs r = (offsets r).image (shift r) := by
  ext s; simp only [succs, mem_filter, mem_univ, true_and, mem_image, row_const]
  refine ⟨fun h => ?_, fun ⟨v, hv, hs⟩ j => by subst hs; rw [pack_shift hv j, pack_shift hv 0, xor_r, xor_r]⟩
  let v := xor2 (pack (s 0)) (pack (r 0))
  have he (j : Fin 7) : xor2 v (pack (r j)) = pack (s j) := by dsimp [v]; rw [← h j, xor_r]
  have hv : v ∈ offsets r := mem_off.2 fun j => by rw [he j]; exact pack_ne _
  exact ⟨v, hv, funext fun j => pack_inj ((pack_shift hv j).trans (he j))⟩

lemma W_pow (n : ℕ) (r : Row) : W n r = (4 - (colors r).card) ^ n := by
  have ucol (x : Row) : (used x).card = (colors x).card := by
    change (univ.image (pack ∘ x)).card = _; rw [← image_image, card_image_of_injective _ pack_inj]; rfl
  induction n generalizing r with
  | zero => simp [W, Valid]
  | succ n ih =>
    have hW : W (n + 1) r = ∑ s ∈ succs r, W n s := by
      unfold W; rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Row)).sum_comp, Fintype.sum_prod_type, succs, sum_filter]
      refine sum_congr rfl fun s _ => ?_
      change (∑ y : Fin n → Row, if Valid (Fin.cons r (Fin.cons s y)) then 1 else 0) = _
      simp only [valid_cons, Fin.cons_zero]
      by_cases hr : rowOK r s
      · rw [if_pos hr]; exact sum_congr rfl fun _ _ => ite_cond_congr (propext ⟨And.right, fun h => ⟨hr, h⟩⟩)
      · simp [hr]
    have hsc : (succs r).card = 4 - (used r).card := by
      rw [succs_img, card_image_of_injOn]
      · have h : (univ.image fun j : Fin 7 => xor2 missing (pack (r j))).card = (used r).card := by
          change (univ.image (xor2 missing ∘ fun j : Fin 7 => pack (r j))).card = _
          rw [← image_image, card_image_of_injective _ (xor_inj missing)]; rfl
        rw [offsets, card_sdiff_of_subset (subset_univ _), h]; simp [Fintype.card_prod]
      · intro v hv w hw he
        have h : pack (shift r v 0) = pack (shift r w 0) := congrArg (fun s : Row => pack (s 0)) he
        rw [pack_shift hv, pack_shift hw] at h
        simpa only [xor_r] using congrArg (fun u => xor2 u (pack (r 0))) h
    rw [hW, sum_congr rfl fun s hs => ?_, sum_const, smul_eq_mul, hsc, ucol, pow_succ, Nat.mul_comm]
    rw [ih s, ← ucol s, ← ucol r]
    rw [succs_img] at hs; obtain ⟨v, hv, rfl⟩ := mem_image.1 hs
    have : used (shift r v) = (used r).image (xor2 v) := by
      unfold used; rw [image_image]; congr 1; funext j; exact pack_shift hv j
    rw [this, card_image_of_injective _ (xor_inj v)]

def expected : ℕ → ℕ | 1 => 1 | 2 => 126 | 3 => 1806 | _ => 0

lemma a_formula (n : ℕ) : a n = 1806 + 378 * 2 ^ n + 3 * 3 ^ n := by
  have ha : a n = ∑ r : Row, W n r := by
    have h1 : a n = ((univ : Finset (Fin (n + 1) → Row)).filter Valid).card := congrArg card (filter_congr fun _ _ => Iff.rfl)
    rw [h1, card_filter, ← (Fin.consEquiv (fun _ : Fin (n + 1) => Row)).sum_comp, Fintype.sum_prod_type]; rfl
  let pc (s : Finset (Fin 3)) := ((univ : Finset Row).filter fun r => colors r = s).card
  have hpc (s : Finset (Fin 3)) : pc s = expected s.card := by
    have hex : ∀ t : Finset (Fin 3), ∑ u ∈ t.powerset, expected u.card = t.card ^ 7 := by decide
    have hps (t : Finset (Fin 3)) : ∑ u ∈ t.powerset, pc u = t.card ^ 7 := by
      let R : Finset Row := univ.filter fun r => ∀ j, r j ∈ t
      have hC : R.card = t.card ^ 7 := by
        rw [show R.card = Fintype.card {r : Row // ∀ j, r j ∈ t} from (Fintype.card_subtype _).symm,
          Fintype.card_congr (Equiv.subtypePiEquivPi : {r : Row // ∀ j, r j ∈ t} ≃ (Fin 7 → ↥t))]; simp
      have sup (r : Row) : colors r ⊆ t ↔ ∀ j, r j ∈ t := by simp [colors, image_subset_iff]
      rw [← hC, card_eq_sum_card_fiberwise (f := colors) (t := t.powerset) fun r hr => mem_powerset.2 ((sup r).2 (mem_filter.1 hr).2)]
      exact sum_congr rfl fun u hu => congrArg card (by
        ext r; simp only [R, mem_filter, mem_univ, true_and]
        exact (and_iff_right_of_imp fun he => (sup r).1 (by rw [he]; exact mem_powerset.1 hu)).symm)
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      have h : ∑ t ∈ s.powerset.erase s, pc t = ∑ t ∈ s.powerset.erase s, expected t.card :=
        sum_congr rfl fun t ht => ih t (ssubset_of_subset_of_ne (mem_powerset.1 (mem_erase.1 ht).2) (mem_erase.1 ht).1)
      have h1 := (sum_erase_add _ pc (mem_powerset_self s)).trans (hps s)
      have h2 := (sum_erase_add _ (fun t => expected t.card) (mem_powerset_self s)).trans (hex s)
      omega
  rw [ha]; simp only [W_pow]
  rw [← sum_fiberwise_of_maps_to' (g := colors) (t := univ) (fun _ _ => mem_univ _) fun s => (4 - s.card) ^ n]
  simp only [sum_const, smul_eq_mul]
  change (∑ s : Finset (Fin 3), pc s * (4 - s.card) ^ n) = _
  simp only [hpc]
  let sz (s : Finset (Fin 3)) : Fin 4 := ⟨s.card, by simpa using Nat.lt_succ_of_le (card_le_univ s)⟩
  have hsz : ∀ k : Fin 4, (univ.filter fun s : Finset (Fin 3) => s.card = k.1).card = Nat.choose 3 k.1 := by decide
  change (∑ s : Finset (Fin 3), expected (sz s).1 * (4 - (sz s).1) ^ n) = _
  rw [← sum_fiberwise_of_maps_to' (g := sz) (t := univ) (fun _ _ => mem_univ _) fun k => expected k.1 * (4 - k.1) ^ n]
  simp only [sum_const, smul_eq_mul, Fin.ext_iff, sz, hsz]
  norm_num [Fin.sum_univ_succ, expected, Nat.choose]; ring

lemma gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * ((1 - X) * (1 - 2 * X) * (1 - 3 * X)) =
    3 * X * (857 - 4027 * X + 4374 * X ^ 2) := by
  set A := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hA
  have e1 : A * ((1 - X) * (1 - 2 * X) * (1 - 3 * X)) = A - C 6 * (A * X ^ 1) + C 11 * (A * X ^ 2) - C 6 * (A * X ^ 3) := by
    simp only [map_ofNat]; ring
  have e2 : (3 * X * (857 - 4027 * X + 4374 * X ^ 2) : ℚ⟦X⟧) = C 2571 * X ^ 1 - C 12081 * X ^ 2 + C 13122 * X ^ 3 := by
    simp only [map_ofNat]; ring
  rw [e1, e2]; ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_C, hA, coeff_mk]
  rcases Nat.lt_or_ge n 4 with hn | hn
  · interval_cases n <;> norm_num [a_formula]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    simp (disch := omega) [Nat.add_sub_assoc]
    simp only [a_formula, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]; ring

end OMA.P_a235882

theorem OMA.solution : type_of% @OMA.S_oeis_a235882.main :=
  ⟨OMA.P_a235882.gf, fun n _ => by simp only [OMA.P_a235882.a_formula, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]; ring⟩

import OMAStatements.S_oeis_a187174

namespace OMA.P_a187174
open OMA.S_oeis_a187174 Finset

abbrev W := Fin 4 × Fin 4 × Fin 4
def cd (j : Fin 4) : ℤ × ℤ := moves.get (show Fin moves.length from j)
lemma ag : Function.Injective cd := by decide
noncomputable def bb (d : ℤ × ℤ) (h : d ∈ moves) : Fin 4 := Classical.choose (List.mem_iff_get.1 h)
def bp (w : W) : Fin 4 → ℤ × ℤ := ![0, cd w.1, cd w.1 + cd w.2.1, cd w.1 + cd w.2.1 + cd w.2.2]
def cc (w : W) : Prop := Function.Injective (bp w)
instance : DecidablePred cc := fun w => inferInstanceAs (Decidable (Function.Injective (bp w)))
abbrev B := {w : W // cc w}

def lo (f : Fin 4 → ℤ) : ℤ := min (min (min (f 0) (f 1)) (f 2)) (f 3)
def hi (f : Fin 4 → ℤ) : ℤ := max (max (max (f 0) (f 1)) (f 2)) (f 3)
def sp (f : Fin 4 → ℤ) : ℕ := (hi f - lo f).toNat
def bx (w : W) (i : Fin 4) : ℤ := (bp w i).1
def by_ (w : W) (i : Fin 4) : ℤ := (bp w i).2

lemma lo_le (f : Fin 4 → ℤ) (i : Fin 4) : lo f ≤ f i := by fin_cases i <;> simp [lo]
lemma le_hi (f : Fin 4 → ℤ) (i : Fin 4) : f i ≤ hi f := by fin_cases i <;> simp [hi]
lemma sp_eq (f : Fin 4 → ℤ) : (sp f : ℤ) = hi f - lo f := Int.toNat_of_nonneg (by linarith [lo_le f 0, le_hi f 0])

lemma ad {n : ℕ} (f : Fin 4 → ℤ) (t : Fin (n - sp f)) (i : Fin 4) :
    0 ≤ (t.1 : ℤ) + f i - lo f ∧ (t.1 : ℤ) + f i - lo f < n := by
  have := t.2; have := lo_le f i; have := le_hi f i; have := sp_eq f; omega

def ae {n : ℕ} (f : Fin 4 → ℤ) (t : Fin (n - sp f)) (i : Fin 4) : Fin n :=
  ⟨((t.1 : ℤ) + f i - lo f).toNat, by have := ad f t i; omega⟩

lemma am {n : ℕ} (f : Fin 4 → ℤ) (b : ℤ) (h : ∀ i, 0 ≤ b + f i ∧ b + f i < n) :
    0 ≤ b + lo f ∧ (b + lo f).toNat < n - sp f := by
  have hlo (i) : -b ≤ f i := by have := (h i).1; omega
  have hhi (i) : f i ≤ (n : ℤ) - b - 1 := by have := (h i).2; omega
  have : -b ≤ lo f := by simp [lo, hlo]
  have : hi f ≤ (n : ℤ) - b - 1 := max_le (max_le (max_le (hhi 0) (hhi 1)) (hhi 2)) (hhi 3)
  have := sp_eq f; omega

abbrev Av (n : ℕ) := Σ w : B, Fin (n - sp (bx w.1)) × Fin (n - sp (by_ w.1))
abbrev Bt (n : ℕ) := {p : Fin 4 → Fin n × Fin n // IsTour n 4 p}

def cb {n : ℕ} (s : Av n) (i : Fin 4) : Fin n × Fin n := (ae (bx s.1.1) s.2.1 i, ae (by_ s.1.1) s.2.2 i)
def bw {n : ℕ} (s : Av n) : ℤ × ℤ := ((s.2.1.1 : ℤ) - lo (bx s.1.1), (s.2.2.1 : ℤ) - lo (by_ s.1.1))

lemma aw {n : ℕ} (s : Av n) (i : Fin 4) : toZ (cb s i) = bw s + bp s.1.1 i := by
  apply Prod.ext
  · change (((ae (bx s.1.1) s.2.1 i).1 : ℕ) : ℤ) = (s.2.1.1 : ℤ) - lo (bx s.1.1) + bx s.1.1 i
    rw [ae, Int.toNat_of_nonneg (ad _ _ _).1]; ring
  · change (((ae (by_ s.1.1) s.2.2 i).1 : ℕ) : ℤ) = (s.2.2.1 : ℤ) - lo (by_ s.1.1) + by_ s.1.1 i
    rw [ae, Int.toNat_of_nonneg (ad _ _ _).1]; ring

lemma ak {n : ℕ} : Function.Injective (@toZ n) := fun q r h =>
  Prod.ext (Fin.ext (by have := congrArg Prod.fst h; change (q.1.1 : ℤ) = r.1.1 at this; omega))
           (Fin.ext (by have := congrArg Prod.snd h; change (q.2.1 : ℤ) = r.2.1 at this; omega))

lemma diff_eq {n : ℕ} (s : Av n) :
    toZ (cb s 1) - toZ (cb s 0) = cd s.1.1.1 ∧
    toZ (cb s 2) - toZ (cb s 1) = cd s.1.1.2.1 ∧
    toZ (cb s 3) - toZ (cb s 2) = cd s.1.1.2.2 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [aw, aw]; simp only [bp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; abel)

def br {n : ℕ} (s : Av n) : Bt n := ⟨cb s, ⟨fun i j h => s.1.2 (add_left_cancel (by rw [← aw, ← aw, h])), fun i j h => by
  have h' : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) := by revert h; fin_cases i <;> fin_cases j <;> decide
  rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [(diff_eq s).1]; exact List.get_mem _ _
  · rw [(diff_eq s).2.1]; exact List.get_mem _ _
  · rw [(diff_eq s).2.2]; exact List.get_mem _ _⟩⟩

lemma ac {n : ℕ} : Function.Injective (@br n) := fun ⟨w, u⟩ ⟨v, z⟩ h => by
  have he (i : Fin 4) : toZ (cb ⟨w, u⟩ i) = toZ (cb ⟨v, z⟩ i) := congrArg (fun p : Bt n => toZ (p.1 i)) h
  have hw : w = v := Subtype.ext (Prod.ext
    (ag (by rw [← (diff_eq ⟨w, u⟩).1, ← (diff_eq ⟨v, z⟩).1, he 0, he 1]))
    (Prod.ext (ag (by rw [← (diff_eq ⟨w, u⟩).2.1, ← (diff_eq ⟨v, z⟩).2.1, he 1, he 2]))
              (ag (by rw [← (diff_eq ⟨w, u⟩).2.2, ← (diff_eq ⟨v, z⟩).2.2, he 2, he 3]))))
  have hb := he 0; rw [aw, aw] at hb
  have hz0 (x : Av n) : bp x.1.1 0 = 0 := rfl
  simp only [hz0, add_zero] at hb; subst hw
  have hx := congrArg Prod.fst hb; have hy := congrArg Prod.snd hb
  dsimp [bw] at hx hy
  have hu : u = z := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  subst hu; rfl

noncomputable def bs {n : ℕ} (p : Bt n) : W := (bb _ (p.2.2 0 1 rfl), bb _ (p.2.2 1 2 rfl), bb _ (p.2.2 2 3 rfl))

lemma ap {n : ℕ} (p : Bt n) (i : Fin 4) : toZ (p.1 i) = toZ (p.1 0) + bp (bs p) i := by
  have h1 : cd (bs p).1 = toZ (p.1 1) - toZ (p.1 0) := Classical.choose_spec (List.mem_iff_get.1 (p.2.2 0 1 rfl))
  have h2 : cd (bs p).2.1 = toZ (p.1 2) - toZ (p.1 1) := Classical.choose_spec (List.mem_iff_get.1 (p.2.2 1 2 rfl))
  have h3 : cd (bs p).2.2 = toZ (p.1 3) - toZ (p.1 2) := Classical.choose_spec (List.mem_iff_get.1 (p.2.2 2 3 rfl))
  fin_cases i
  · change toZ (p.1 0) = toZ (p.1 0) + 0; abel
  · change toZ (p.1 1) = toZ (p.1 0) + cd (bs p).1; rw [h1]; abel
  · change toZ (p.1 2) = toZ (p.1 0) + (cd (bs p).1 + cd (bs p).2.1); rw [h1, h2]; abel
  · change toZ (p.1 3) = toZ (p.1 0) + (cd (bs p).1 + cd (bs p).2.1 + cd (bs p).2.2); rw [h1, h2, h3]; abel

lemma bnd {n : ℕ} (p : Bt n) :
    (∀ i, 0 ≤ (toZ (p.1 0)).1 + bx (bs p) i ∧ (toZ (p.1 0)).1 + bx (bs p) i < n) ∧
    (∀ i, 0 ≤ (toZ (p.1 0)).2 + by_ (bs p) i ∧ (toZ (p.1 0)).2 + by_ (bs p) i < n) :=
  ⟨fun i => by have h : ((p.1 i).1.1 : ℤ) = (toZ (p.1 0)).1 + bx (bs p) i := congrArg Prod.fst (ap p i); rw [← h]; exact ⟨Nat.cast_nonneg _, Nat.cast_lt.2 (p.1 i).1.2⟩,
   fun i => by have h : ((p.1 i).2.1 : ℤ) = (toZ (p.1 0)).2 + by_ (bs p) i := congrArg Prod.snd (ap p i); rw [← h]; exact ⟨Nat.cast_nonneg _, Nat.cast_lt.2 (p.1 i).2.2⟩⟩

noncomputable def bn {n : ℕ} (p : Bt n) : Av n :=
  ⟨⟨bs p, fun i j h => p.2.1 (ak (by rw [ap p i, ap p j, h]))⟩,
    ⟨((toZ (p.1 0)).1 + lo (bx (bs p))).toNat, (am _ _ (bnd p).1).2⟩,
    ⟨((toZ (p.1 0)).2 + lo (by_ (bs p))).toNat, (am _ _ (bnd p).2).2⟩⟩

lemma al {n : ℕ} (p : Bt n) : br (bn p) = p := Subtype.ext (funext fun i => ak (by
  change toZ (cb (bn p) i) = toZ (p.1 i); rw [aw, ap p i]
  have hbw : bw (bn p) = toZ (p.1 0) := Prod.ext
    (by change (((((toZ (p.1 0)).1 + lo (bx (bs p))).toNat) : ℤ) - lo (bx (bs p))) = _; rw [Int.toNat_of_nonneg (am _ _ (bnd p).1).1]; ring)
    (by change (((((toZ (p.1 0)).2 + lo (by_ (bs p))).toNat) : ℤ) - lo (by_ (bs p))) = _; rw [Int.toNat_of_nonneg (am _ _ (bnd p).2).1]; ring)
  rw [hbw]; rfl))

def an (n : ℕ) : ℕ := ∑ w : B, (n - sp (bx w.1)) * (n - sp (by_ w.1))

lemma bu (n : ℕ) : a n = an n := by
  have e : Bt n ≃ Av n := ⟨bn, br, al, fun s => ac (al (br s))⟩
  calc a n = Fintype.card (Bt n) := (Fintype.card_subtype (IsTour n 4)).symm
    _ = Fintype.card (Av n) := Fintype.card_congr e
    _ = an n := by simp only [an, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
lemma az : (∀ w : B, sp (bx w.1) ≤ 6 ∧ sp (by_ w.1) ≤ 6) ∧
    Fintype.card B = 36 ∧ (∑ w : B, (sp (bx w.1) + sp (by_ w.1))) = 260 ∧
    (∑ w : B, sp (bx w.1) * sp (by_ w.1)) = 440 := by decide

lemma bc (n : ℕ) (hn : 5 < n) : (a n : ℤ) = 36 * n ^ 2 - 260 * n + 440 := by
  obtain ⟨hb, hc, hl, hk⟩ := az
  have hl' : (∑ w : B, ((sp (bx w.1) : ℤ) + sp (by_ w.1))) = 260 := by exact_mod_cast hl
  have hk' : (∑ w : B, (sp (bx w.1) : ℤ) * sp (by_ w.1)) = 440 := by exact_mod_cast hk
  rw [bu, an, Nat.cast_sum]
  calc _ = ∑ w : B, ((n : ℤ) ^ 2 - ((sp (bx w.1) : ℤ) + sp (by_ w.1)) * n + (sp (bx w.1) : ℤ) * sp (by_ w.1)) :=
      sum_congr rfl fun w _ => by
        rw [Nat.cast_mul, Nat.cast_sub ((hb w).1.trans (by omega)), Nat.cast_sub ((hb w).2.trans (by omega))]; ring
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const, card_univ, hc, hl', hk']; norm_num [nsmul_eq_mul]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
lemma ax : an 0 = 0 ∧ an 1 = 0 ∧ an 2 = 0 ∧ an 3 = 0 ∧ an 4 = 8 ∧ an 5 = 48 ∧ an 6 = 176 ∧ an 7 = 384 ∧ an 8 = 664 := by decide

lemma ab : PowerSeries.mk (fun n => (a n : ℤ)) * (1 - PowerSeries.X) ^ 3 =
    8 * PowerSeries.X ^ 4 * (1 + 3 * PowerSeries.X + 7 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3 - PowerSeries.X ^ 4) := by
  let X : PowerSeries ℤ := PowerSeries.X; let C := PowerSeries.C (R := ℤ); let p := PowerSeries.mk fun n => (a n : ℤ)
  have hL : p * (1 - X) ^ 3 = p - C 3 * (p * X ^ 1) + C 3 * (p * X ^ 2) - p * X ^ 3 := by dsimp [C]; simp only [map_ofNat]; ring
  have hR : 8 * X ^ 4 * (1 + 3 * X + 7 * X ^ 2 - X ^ 3 - X ^ 4) =
      C 8 * X ^ 4 + C 24 * X ^ 5 + C 56 * X ^ 6 - C 8 * X ^ 7 - C 8 * X ^ 8 := by dsimp [C]; simp only [map_ofNat]; ring
  change p * (1 - X) ^ 3 = _; rw [hL, hR]; ext d; dsimp only [p, C, X]
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul_X_pow]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]
  by_cases hd : d ≤ 8
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ax
    interval_cases d <;> simp [bu, h0, h1, h2, h3, h4, h5, h6, h7, h8]
  · simp only [if_pos (show 1 ≤ d by omega), if_pos (show 2 ≤ d by omega), if_pos (show 3 ≤ d by omega),
      if_neg (show d ≠ 4 by omega), if_neg (show d ≠ 5 by omega), if_neg (show d ≠ 6 by omega),
      if_neg (show d ≠ 7 by omega), if_neg (show d ≠ 8 by omega), add_zero, sub_zero]
    rw [bc d (by omega), bc (d - 1) (by omega), bc (d - 2) (by omega), bc (d - 3) (by omega),
      Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring

end OMA.P_a187174

theorem OMA.solution : type_of% @OMA.S_oeis_a187174.main := ⟨OMA.P_a187174.bc, OMA.P_a187174.ab⟩

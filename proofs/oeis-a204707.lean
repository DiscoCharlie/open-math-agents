import OMAStatements.S_oeis_a204707
import Mathlib.Tactic

namespace OMA.P_a204707
open OMA.S_oeis_a204707 PowerSeries

abbrev Row := Bool × Bool × Bool
def adj (r1 r2 : Row) : Bool := decide (blockPerm r1.1 r1.2.1 r2.1 r2.2.1 = 1 ∧ blockPerm r1.2.1 r1.2.2 r2.2.1 r2.2.2 = 1)
def stepVec (v : Row → ℤ) (r2 : Row) : ℤ := ∑ r1 : Row, if adj r1 r2 then v r1 else 0
def isValid1 (n : ℕ) (A : Fin (n + 1) × Fin 3 → Bool) : Prop :=
  ∀ (i : Fin n) (j : Fin 2), blockPerm (A (⟨i.1, by omega⟩, ⟨j.1, by omega⟩)) (A (⟨i.1, by omega⟩, ⟨j.1 + 1, by omega⟩))
    (A (⟨i.1 + 1, by omega⟩, ⟨j.1, by omega⟩)) (A (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩)) = 1
instance (n : ℕ) (A : Fin (n + 1) × Fin 3 → Bool) : Decidable (isValid1 n A) := by unfold isValid1; infer_instance
def p1 (n : ℕ) : ℕ := (Finset.univ.filter fun A : Fin (n + 1) × Fin 3 → Bool => isValid1 n A).card

open scoped Classical in
lemma A_eq (n : ℕ) (hn : 1 ≤ n) : A204707 n = 1 + p1 n := by
  have hle (a b c d : Bool) : blockPerm a b c d ≤ 2 := by cases a <;> cases b <;> cases c <;> cases d <;> decide
  have heq2 (a b c d : Bool) : blockPerm a b c d = 2 ↔ a = true ∧ b = true ∧ c = true ∧ d = true := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  unfold A204707 p1
  set S1 := Finset.univ.filter fun A : Fin (n + 1) × Fin 3 → Bool => isValid1 n A
  set allT : Fin (n + 1) × Fin 3 → Bool := fun _ => true
  have hS : (Finset.univ.filter fun A : Fin (n + 1) × Fin 3 → Bool => ∃ p : ℕ, p ≠ 0 ∧ ∀ (i : Fin n) (j : Fin 2),
      blockPerm (A (⟨i.1, by omega⟩, ⟨j.1, by omega⟩)) (A (⟨i.1, by omega⟩, ⟨j.1 + 1, by omega⟩))
        (A (⟨i.1 + 1, by omega⟩, ⟨j.1, by omega⟩)) (A (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩)) = p) = insert allT S1 := by
    ext A; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, isValid1]
    refine ⟨?_, fun h => h.elim (fun h => h ▸ ⟨2, by omega, fun _ _ => by simp [allT, blockPerm]⟩) (fun h => ⟨1, by omega, h⟩)⟩
    rintro ⟨p, hp0, hA⟩
    have : p ≤ 2 := hA ⟨0, by omega⟩ ⟨0, by omega⟩ ▸ hle _ _ _ _
    rcases (show p = 1 ∨ p = 2 by omega) with rfl | rfl
    · exact Or.inr hA
    · left; funext ⟨x, y⟩
      by_cases hx : x.1 < n
      · by_cases hy : y.1 < 2
        · exact ((heq2 _ _ _ _).1 (hA ⟨x.1, hx⟩ ⟨y.1, hy⟩)).1
        · rw [show y = ⟨2, by omega⟩ from Fin.ext (by have := y.2; dsimp; omega)]
          exact ((heq2 _ _ _ _).1 (hA ⟨x.1, hx⟩ ⟨1, by omega⟩)).2.1
      · rw [show x = ⟨n, by omega⟩ from Fin.ext (by have := x.2; dsimp; omega)]
        have hidx : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
        by_cases hy : y.1 < 2
        · simpa [hidx] using ((heq2 _ _ _ _).1 (hA ⟨n - 1, by omega⟩ ⟨y.1, hy⟩)).2.2.1
        · rw [show y = ⟨2, by omega⟩ from Fin.ext (by have := y.2; dsimp; omega)]
          simpa [hidx] using ((heq2 _ _ _ _).1 (hA ⟨n - 1, by omega⟩ ⟨1, by omega⟩)).2.2.2
  have hnm : allT ∉ S1 := fun h => by have h0 := (Finset.mem_filter.1 h).2 ⟨0, by omega⟩ ⟨0, by omega⟩; simp [allT, blockPerm] at h0
  rw [congrArg Finset.card hS, Finset.card_insert_of_notMem hnm]; omega

abbrev Walk {n : ℕ} (x : Fin (n + 1) → Row) : Prop := ∀ i : Fin n, adj (x i.castSucc) (x i.succ) = true
def rc (n : ℕ) (r : Row) : ℤ := ∑ y : Fin n → Row, if Walk (Fin.cons r y) then 1 else 0
def cc (u v : ℤ) (r : Row) : ℤ := if r.2.1 then v else if r.1 && r.2.2 then u else 0
def cnts : ℕ → ℤ × ℤ | 0 => (4, 2) | m + 1 => let c := cnts m; (4 * c.2, c.1 + c.2)

lemma p1_form (m : ℕ) : (p1 (m + 1) : ℤ) = (cnts m).1 + 4 * (cnts m).2 := by
  let re : (Fin 3 → Bool) ≃ Row := ⟨fun f => (f 0, f 1, f 2), fun r j => ![r.1, r.2.1, r.2.2] j, fun f => by funext j; fin_cases j <;> rfl, fun _ => rfl⟩
  have hsum (n : ℕ) : (p1 n : ℤ) = ∑ r : Row, rc n r := by
    simp only [p1, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    let e := (Equiv.curry (Fin (n + 1)) (Fin 3) Bool).trans (Equiv.piCongrRight fun _ => re)
    calc (∑ x : Fin (n + 1) × Fin 3 → Bool, if isValid1 n x then (1 : ℤ) else 0)
        = ∑ y : Fin (n + 1) → Row, if Walk y then 1 else 0 :=
          Fintype.sum_equiv e _ _ fun _ => ite_cond_congr (propext (by simp only [isValid1, Walk, Fin.forall_fin_two, adj, decide_eq_true_eq]; rfl))
      _ = _ := by rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Row)).sum_comp, Fintype.sum_prod_type]; rfl
  have hstep (n : ℕ) (r : Row) : rc (n + 1) r = stepVec (rc n) r := by
    have hsw : ∀ a b : Row, adj a b = adj b a := by decide
    have hwc (r : Row) (y : Fin (n + 1) → Row) : Walk (Fin.cons r y) ↔ adj r (y 0) = true ∧ Walk y := by
      simp only [Walk, Fin.forall_fin_succ, Fin.castSucc_zero, Fin.cons_zero, ← Fin.succ_castSucc, Fin.cons_succ]
    unfold rc stepVec
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Row)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    change (∑ y : Fin n → Row, if Walk (Fin.cons r (Fin.cons t y)) then 1 else 0) = _
    simp only [hwc, Fin.cons_zero, hsw r t]
    by_cases h : adj t r = true <;> simp [h]
  have hrc (k : ℕ) : rc (k + 1) = cc (cnts k).1 (cnts k).2 := by
    induction k with
    | zero => funext r; rw [hstep, show rc 0 = fun _ => 1 from funext fun _ => by simp [rc, Walk]]; revert r; decide
    | succ k ih =>
      funext r; rw [hstep, ih]
      change stepVec (cc (cnts k).1 (cnts k).2) r = cc (4 * (cnts k).2) ((cnts k).1 + (cnts k).2) r
      simp only [stepVec, Fintype.sum_prod_type, Fintype.sum_bool]
      rcases r with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> simp [adj, blockPerm, cc] <;> ring
  rw [hsum, hrc]; simp [Fintype.sum_prod_type, Fintype.sum_bool, cc]; ring

lemma p1_rec (m : ℕ) : (p1 (m + 3) : ℤ) = p1 (m + 2) + 4 * p1 (m + 1) := by
  rw [p1_form (m + 2), p1_form (m + 1), p1_form m]; simp only [cnts]; ring

lemma p1_sm : p1 1 = 12 ∧ p1 2 = 32 ∧ p1 3 = 80 := by
  have h1 := p1_form 0; have h2 := p1_form 1; have h3 := p1_form 2
  norm_num [cnts] at h1 h2 h3; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

lemma gf : (1 - X) * (1 - X - 4 * X ^ 2) * mk (fun n => if n = 0 then (0 : ℤ) else (A204707 n : ℤ)) =
    X * (13 + 7 * X - 24 * X ^ 2) := by
  set F : PowerSeries ℤ := mk fun n => if n = 0 then 0 else (A204707 n : ℤ)
  have hL : (1 - X) * (1 - X - 4 * X ^ 2) * F = F - C 2 * (X ^ 1 * F) - C 3 * (X ^ 2 * F) + C 4 * (X ^ 3 * F) := by simp only [map_ofNat]; ring
  have hR : (X : PowerSeries ℤ) * (13 + 7 * X - 24 * X ^ 2) = C 13 * X + C 7 * X ^ 2 - C 24 * X ^ 3 := by simp only [map_ofNat]; ring
  rw [hL, hR]; ext n; simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_X]
  obtain ⟨h1, h2, h3⟩ := p1_sm
  have a1 : A204707 1 = 13 := by rw [A_eq 1 le_rfl, h1]
  have a2 : A204707 2 = 33 := by rw [A_eq 2 (by omega), h2]
  have a3 : A204707 3 = 81 := by rw [A_eq 3 (by omega), h3]
  by_cases hn : n ≤ 3
  · interval_cases n <;> simp [F, a1, a2, a3]
  · have wT {p : Prop} [Decidable p] {x y : ℤ} (h : p) : (if p then x else y) = x := if_pos h
    have wF {p : Prop} [Decidable p] {x y : ℤ} (h : ¬p) : (if p then x else y) = y := if_neg h
    simp (disch := omega) only [F, coeff_mk, wT, wF, mul_zero, sub_zero, add_zero]
    have hA (k : ℕ) : (A204707 (k + 1) : ℤ) = 1 + p1 (k + 1) := by exact_mod_cast A_eq (k + 1) (by omega)
    have hr1 := p1_rec (n - 4); have hr2 := p1_rec (n - 3)
    have h0 := hA (n - 1); have h1' := hA (n - 2); have h2' := hA (n - 3); have h3' := hA (n - 4)
    simp only [show n - 1 + 1 = n by omega, show n - 2 + 1 = n - 1 by omega, show n - 3 + 1 = n - 2 by omega,
      show n - 4 + 1 = n - 3 by omega, show n - 4 + 3 = n - 1 by omega, show n - 4 + 2 = n - 2 by omega,
      show n - 3 + 3 = n by omega, show n - 3 + 2 = n - 1 by omega] at h0 h1' h2' h3' hr1 hr2
    linarith

lemma binet (n : ℕ) (hn : 1 ≤ n) : (A204707 n : ℝ) = 1 + ((2 : ℝ) ^ (-1 - (n : ℤ)) *
    ((1 - Real.sqrt 17) ^ n * (-19 + 5 * Real.sqrt 17) + (1 + Real.sqrt 17) ^ n * (19 + 5 * Real.sqrt 17))) / Real.sqrt 17 := by
  have hs_pos : (0 : ℝ) < Real.sqrt 17 := Real.sqrt_pos.2 (by norm_num)
  have hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  set s := Real.sqrt 17; set r1 : ℝ := (1 + s) / 2; set r2 : ℝ := (1 - s) / 2
  rw [show (A204707 n : ℝ) = 1 + (p1 n : ℝ) by exact_mod_cast A_eq n hn]; congr 1
  have hbe : ((2 : ℝ) ^ (-1 - (n : ℤ)) * ((1 - s) ^ n * (-19 + 5 * s) + (1 + s) ^ n * (19 + 5 * s))) / s =
      ((-19 + 5 * s) * r2 ^ n + (19 + 5 * s) * r1 ^ n) / (2 * s) := by
    have hp : (2 : ℝ) ^ (-1 - (n : ℤ)) = ((2 : ℝ) ^ n)⁻¹ / 2 := by
      rw [show (-1 : ℤ) - (n : ℤ) = -(n : ℤ) + (-1) by ring, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast]; norm_num; ring
    simp only [hp, r1, r2, div_eq_mul_inv, mul_pow, inv_pow]; ring
  rw [hbe]; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [eq_div_iff (by positivity : (2 : ℝ) * s ≠ 0)]
  have hq1 : r1 ^ 2 = r1 + 4 := by have : r1 ^ 2 - (r1 + 4) = (s ^ 2 - 17) / 4 := (by simp only [r1]; ring); linarith
  have hq2 : r2 ^ 2 = r2 + 4 := by have : r2 ^ 2 - (r2 + 4) = (s ^ 2 - 17) / 4 := (by simp only [r2]; ring); linarith
  clear hn hbe
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨h1, h2, _⟩ := p1_sm
    rcases k with _ | _ | m
    · rw [show (0 : ℕ) + 1 = 1 from rfl, h1]; simp only [r1, r2, pow_one]; norm_num; ring
    · rw [show (1 : ℕ) + 1 = 2 from rfl, h2]
      have : (-19 + 5 * s) * r2 ^ 2 + (19 + 5 * s) * r1 ^ 2 - 32 * (2 * s) = (5 * (s ^ 2 - 17) / 2) * s := by simp only [r1, r2]; ring
      rw [show (5 * (s ^ 2 - 17) / 2) * s = 0 by rw [hs]; ring] at this; norm_num; linarith
    · have hrec : (p1 (m + 3) : ℝ) = p1 (m + 2) + 4 * p1 (m + 1) := by exact_mod_cast p1_rec m
      have ih1 := ih (m + 1) (by omega); have ih0 := ih m (by omega)
      rw [show m + 1 + 1 = m + 2 by omega] at ih1
      rw [show m + 2 + 1 = m + 3 by omega, hrec, show r1 ^ (m + 3) = r1 ^ (m + 2) + 4 * r1 ^ (m + 1) by linear_combination r1 ^ (m + 1) * hq1,
        show r2 ^ (m + 3) = r2 ^ (m + 2) + 4 * r2 ^ (m + 1) by linear_combination r2 ^ (m + 1) * hq2]; linear_combination ih1 + 4 * ih0

end OMA.P_a204707

theorem OMA.solution : type_of% @OMA.S_oeis_a204707.main := ⟨OMA.P_a204707.gf, OMA.P_a204707.binet⟩

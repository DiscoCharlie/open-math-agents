import OMAStatements.S_oeis_a269496
import Mathlib

namespace OMA.P269496
open OMA.S_oeis_a269496 PowerSeries Classical

private def adj1 {q : ℕ} (x y : Fin q) : Prop := x.val = y.val + 1 ∨ y.val = x.val + 1
private abbrev W (n : ℕ) := Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)
private def b1 {n : ℕ} (x : W n) : Prop := x.2.1 = x.1 ∧ x.2.2.2.1 = x.2.2.1 ∧ adj1 x.1 x.2.2.1
private def b2 {n : ℕ} (x : W n) : Prop := x.2.1 = x.1 ∧ x.2.2.1 ≠ x.2.2.2.1 ∧ x.2.2.2.2 = x.2.2.2.1 ∧ adj1 x.1 x.2.2.2.1
private def b3 {n : ℕ} (x : W n) : Prop := x.2.1 ≠ x.1 ∧ x.2.2.1 = x.2.1 ∧ x.2.2.2.2 = x.2.2.2.1 ∧ adj1 x.2.1 x.2.2.2.1

private lemma hbad_iff {n : ℕ} (x : W n) :
    ¬ allowed (repeats x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) = true ↔ b1 x ∨ b2 x ∨ b3 x := by
  rcases x with ⟨a, b, c, d, e⟩; unfold b1 b2 b3 adj1; dsimp only
  rcases eq_or_ne b a with rfl | h1 <;> rcases eq_or_ne c b with rfl | h2 <;>
    rcases eq_or_ne d c with rfl | h3 <;> rcases eq_or_ne e d with rfl | h4 <;>
    simp_all [repeats, allowed, Fin.ext_iff] <;> (constructor <;> intro h <;> omega)

private lemma count_eq (n : ℕ) :
    count n = (n : ℚ) ^ 5 + 5 * n ^ 4 + 10 * n ^ 3 + 4 * n ^ 2 + 3 * n + 1 := by
  have hadj : Fintype.card { p : Fin (n + 1) × Fin (n + 1) // adj1 p.1 p.2 } = 2 * n := by
    let e : Fin n ⊕ Fin n ≃ { p : Fin (n + 1) × Fin (n + 1) // adj1 p.1 p.2 } :=
      { toFun := Sum.elim (fun i => ⟨(i.succ, i.castSucc), Or.inl rfl⟩) (fun i => ⟨(i.castSucc, i.succ), Or.inr rfl⟩)
        invFun := fun ⟨p, hp⟩ => if h : p.1.val = p.2.val + 1 then Sum.inl ⟨p.2.val, by have := p.1.isLt; omega⟩
          else Sum.inr ⟨p.1.val, by have := p.2.isLt; have := hp.resolve_left h; omega⟩
        left_inv := fun s => by rcases s with i | i <;> simp [show ¬ i.val = i.val + 1 + 1 by omega]
        right_inv := fun ⟨⟨a, b⟩, h⟩ => by
          apply Subtype.ext; dsimp only; split_ifs with h1
          · exact Prod.ext (Fin.ext (by simp [h1])) (Fin.ext rfl)
          · have h2 : b.val = a.val + 1 := h.resolve_left h1
            exact Prod.ext (Fin.ext rfl) (Fin.ext (by simp [h2])) }
    simpa [two_mul] using (Fintype.card_congr e).symm
  have hne (d : Fin (n + 1)) : Fintype.card { c : Fin (n + 1) // c ≠ d } = n := by
    simp [Fintype.card_subtype_compl]
  have hb1 : Fintype.card { x : W n // b1 x } = 2 * n * (n + 1) := by
    let e : { x : W n // b1 x } ≃ { p : Fin (n + 1) × Fin (n + 1) // adj1 p.1 p.2 } × Fin (n + 1) :=
      ⟨fun ⟨x, hx⟩ => (⟨(x.1, x.2.2.1), hx.2.2⟩, x.2.2.2.2),
       fun ⟨p, e⟩ => ⟨(p.1.1, p.1.1, p.1.2, p.1.2, e), ⟨rfl, rfl, p.2⟩⟩,
       fun ⟨⟨a, b, c, d, e⟩, ⟨h1, h2, _⟩⟩ => by apply Subtype.ext; dsimp at h1 h2 ⊢; rw [h1, h2],
       fun _ => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_prod, hadj, Fintype.card_fin]
  have hb2 : Fintype.card { x : W n // b2 x } = 2 * n * n := by
    let e : { x : W n // b2 x } ≃ Σ p : { p : Fin (n + 1) × Fin (n + 1) // adj1 p.1 p.2 }, { c : Fin (n + 1) // c ≠ p.1.2 } :=
      ⟨fun ⟨x, hx⟩ => ⟨⟨(x.1, x.2.2.2.1), hx.2.2.2⟩, ⟨x.2.2.1, hx.2.1⟩⟩,
       fun ⟨p, c⟩ => ⟨(p.1.1, p.1.1, c.1, p.1.2, p.1.2), ⟨rfl, c.2, rfl, p.2⟩⟩,
       fun ⟨⟨a, b, c, d, e⟩, ⟨h1, _, h3, _⟩⟩ => by apply Subtype.ext; dsimp at h1 h3 ⊢; rw [h1, h3],
       fun _ => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_sigma]; simp [hne, hadj]
  have hb3 : Fintype.card { x : W n // b3 x } = 2 * n * n := by
    let e : { x : W n // b3 x } ≃ Σ p : { p : Fin (n + 1) × Fin (n + 1) // adj1 p.1 p.2 }, { a : Fin (n + 1) // a ≠ p.1.1 } :=
      ⟨fun ⟨x, hx⟩ => ⟨⟨(x.2.1, x.2.2.2.1), hx.2.2.2⟩, ⟨x.1, hx.1.symm⟩⟩,
       fun ⟨p, a⟩ => ⟨(a.1, p.1.1, p.1.1, p.1.2, p.1.2), ⟨a.2.symm, rfl, rfl, p.2⟩⟩,
       fun ⟨⟨a, b, c, d, e⟩, ⟨_, h2, h3, _⟩⟩ => by apply Subtype.ext; dsimp at h2 h3 ⊢; rw [h2, h3],
       fun _ => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_sigma]; simp [hne, hadj]
  have hbad : Fintype.card { x : W n // ¬ allowed (repeats x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) = true } =
      2 * n * (n + 1) + 2 * n * n + 2 * n * n := by
    let e : { x : W n // ¬ allowed (repeats x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) = true } ≃
        { x : W n // b1 x } ⊕ { x : W n // b2 x } ⊕ { x : W n // b3 x } :=
      ⟨fun ⟨x, hx⟩ => if h1 : b1 x then Sum.inl ⟨x, h1⟩
        else if h2 : b2 x then Sum.inr (Sum.inl ⟨x, h2⟩)
        else Sum.inr (Sum.inr ⟨x, ((hbad_iff x).mp hx).resolve_left h1 |>.resolve_left h2⟩),
       Sum.elim (fun ⟨x, h⟩ => ⟨x, (hbad_iff x).mpr (Or.inl h)⟩)
         (Sum.elim (fun ⟨x, h⟩ => ⟨x, (hbad_iff x).mpr (Or.inr (Or.inl h))⟩)
           (fun ⟨x, h⟩ => ⟨x, (hbad_iff x).mpr (Or.inr (Or.inr h))⟩)),
       fun ⟨x, _⟩ => by dsimp only; split_ifs <;> rfl,
       fun y => by
         rcases y with ⟨x, h1⟩ | ⟨x, h2⟩ | ⟨x, h3⟩
         · simp [h1]
         · simp [show ¬ b1 x from fun h => h2.2.1 h.2.1.symm, h2]
         · simp [show ¬ b1 x from fun h => h3.1 h.1, show ¬ b2 x from fun h => h3.1 h.1]⟩
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, hb1, hb2, hb3]; ring
  have hsum : count n = (Fintype.card { x : W n // allowed (repeats x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) = true } : ℚ) := by
    unfold count
    have heq : (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1), ∑ d : Fin (n + 1), ∑ e : Fin (n + 1),
        if allowed (repeats a b c d e) then (1 : ℚ) else 0) =
        ∑ x : W n, if allowed (repeats x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) = true then (1 : ℚ) else 0 := by
      simp only [W, Fintype.sum_prod_type]
    rw [heq, Finset.sum_boole, Fintype.card_subtype]
  have hW : Fintype.card (W n) = (n + 1) ^ 5 := by simp [W, Fintype.card_prod]; ring
  have hcompl := Fintype.card_subtype_compl (fun x : W n => allowed (repeats x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) = true)
  have hle : Fintype.card { x : W n // allowed (repeats x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) = true } ≤ (n + 1) ^ 5 :=
    hW ▸ Fintype.card_subtype_le _
  rw [hbad, hW] at hcompl
  have hq : (Fintype.card { x : W n // allowed (repeats x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) = true } : ℚ) +
      (2 * (n : ℚ) * (n + 1) + 2 * n * n + 2 * n * n) = (n + 1 : ℚ) ^ 5 := by
    exact_mod_cast (show _ + (2 * n * (n + 1) + 2 * n * n + 2 * n * n) = (n + 1) ^ 5 by omega)
  rw [hsum]; linarith

private lemma terms_rec (n : ℕ) :
    terms (n + 7) = 6 * terms (n + 6) - 15 * terms (n + 5) +
      20 * terms (n + 4) - 15 * terms (n + 3) + 6 * terms (n + 2) - terms (n + 1) := by
  simp only [terms, count_eq]; push_cast; ring

end OMA.P269496

open OMA.S_oeis_a269496 OMA.P269496 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a269496.main :=
  ⟨count_eq, terms_rec, by
    have hL : (1 - X : ℚ⟦X⟧) ^ 6 * mk terms =
        mk terms - C 6 * (X ^ 1 * mk terms) + C 15 * (X ^ 2 * mk terms) -
        C 20 * (X ^ 3 * mk terms) + C 15 * (X ^ 4 * mk terms) -
        C 6 * (X ^ 5 * mk terms) + X ^ 6 * mk terms := by
      simp only [map_ofNat]; ring
    have hR : (X * (24 + 71 * X + 34 * X ^ 2 - 18 * X ^ 3 + 10 * X ^ 4 - X ^ 5) : ℚ⟦X⟧) =
        C 24 * X ^ 1 + C 71 * X ^ 2 + C 34 * X ^ 3 - C 18 * X ^ 4 + C 10 * X ^ 5 - X ^ 6 := by
      simp only [map_ofNat]; ring
    rw [hL, hR]; ext k
    simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
    rcases k with _ | _ | _ | _ | _ | _ | _ | m
    · simp [terms]
    · simp [terms, count_eq]; norm_num
    · simp [terms, count_eq]; norm_num
    · simp [terms, count_eq]; norm_num
    · simp [terms, count_eq]; norm_num
    · simp [terms, count_eq]; norm_num
    · simp [terms, count_eq]; norm_num
    · have hr := terms_rec m
      simp only [show 1 ≤ m + 7 by omega, show 2 ≤ m + 7 by omega, show 3 ≤ m + 7 by omega,
        show 4 ≤ m + 7 by omega, show 5 ≤ m + 7 by omega, show 6 ≤ m + 7 by omega,
        show m + 7 ≠ 1 by omega, show m + 7 ≠ 2 by omega, show m + 7 ≠ 3 by omega,
        show m + 7 ≠ 4 by omega, show m + 7 ≠ 5 by omega, show m + 7 ≠ 6 by omega,
        ↓reduceIte, mul_zero, add_zero, sub_zero]
      rw [show m + 1 + 1 + 1 + 1 + 1 + 1 + 1 = m + 7 by omega,
        show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega,
        show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega,
        show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      linarith⟩

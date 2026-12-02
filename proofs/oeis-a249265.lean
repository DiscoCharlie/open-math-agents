import OMAStatements.S_oeis_a249265
import Mathlib

namespace OMA.A249265Proof
open Nat List OMA.S_oeis_a249265

lemma ft_length (n : ℕ) : (firstTerms n).length = n := by
  induction n with | zero => rfl | succ n ih => simp [firstTerms, ih]

lemma nextTerm_eq (l : List ℕ) (x0 : ℕ) (hmem : x0 ∉ l)
    (hsum : ∃ k : ℕ, l.sum + x0 = (l.length + 1) * fib k)
    (hmin : ∀ x < x0, x ∉ l → ∀ k : ℕ, l.sum + x ≠ (l.length + 1) * fib k) : nextTerm l = x0 := by
  refine le_antisymm (Nat.sInf_le ⟨hmem, hsum⟩) ?_
  by_contra h; obtain ⟨h1, k, hk⟩ := sInf_mem (⟨x0, hmem, hsum⟩ : ({x : ℕ | x ∉ l ∧ ∃ k : ℕ, l.sum + x = (l.length + 1) * fib k}).Nonempty)
  exact hmin _ (gt_of_not_le h) h1 k hk

lemma not_fib_of (v N : ℕ) (hN : v < fib N) (h : ∀ s < N, fib s ≠ v) (s : ℕ) : fib s ≠ v := by
  rcases lt_or_ge s N with hs | hs
  · exact h s hs
  · have := fib_mono hs; omega

lemma not_fib_E (j : ℕ) (hj : 5 ≤ j) : ∀ s, fib s ≠ fib (j + 1) + 2 * j * fib j := by
  rcases (show j = 5 ∨ 6 ≤ j by omega) with rfl | hj6
  · rw [show fib (5 + 1) + 2 * 5 * fib 5 = 58 by decide]
    exact not_fib_of 58 11 (by decide) (by decide)
  · have hD : 2 * j < fib (j + 1) := by
      induction j, hj6 using le_induction with
      | base => decide
      | succ j hj ih =>
        have : fib (j + 1 + 1) = fib j + fib (j + 1) := fib_add_two
        have : 2 ≤ fib j := (by decide : fib 3 = 2) ▸ fib_mono (by omega); omega
    have hFj : 0 < fib j := fib_pos.mpr (by omega)
    intro s hs
    rcases (show s ≤ j + 2 ∨ j + 3 ≤ s by omega) with hs1 | hs1
    · have := fib_mono hs1; have : fib (j + 2) = fib j + fib (j + 1) := fib_add_two
      have := mul_le_mul_right (fib j) hj6; linarith
    · obtain ⟨t, rfl⟩ : ∃ t, s = j + t + 1 := ⟨s - j - 1, by omega⟩
      rw [fib_add j t] at hs
      have : 2 ≤ fib (t + 1) := (by decide : fib 3 = 2) ▸ fib_mono (by omega)
      obtain ⟨u, hu⟩ : ∃ u, fib (t + 1) = u + 1 := ⟨fib (t + 1) - 1, by omega⟩
      rw [hu, mul_add, mul_one] at hs
      have hs' : fib j * fib t + fib (j + 1) * u = 2 * j * fib j := by omega
      have hdvd : fib j ∣ fib (j + 1) * u :=
        (Nat.dvd_add_right (dvd_mul_right _ _)).mp (hs'.symm ▸ dvd_mul_left _ _)
      have hle : fib j ≤ u := le_of_dvd (by omega) ((fib_coprime_fib_succ j).dvd_of_dvd_mul_left hdvd)
      have := mul_le_mul_left (fib (j + 1)) hle
      have := mul_le_mul_right (fib j) (show 2 * j + 1 ≤ fib (j + 1) by omega)
      linarith [zero_le (fib j * fib t)]

def InvA (m : ℕ) : Prop :=
  (firstTerms (2 * m + 1)).sum = (2 * m + 1) * fib (m + 2) ∧
  fib (m + 2) ∈ firstTerms (2 * m + 1) ∧
  (∀ x ∈ firstTerms (2 * m + 1), x < fib (m + 2) + 2 * (m + 1) * fib (m + 1)) ∧
  (∀ x ∈ firstTerms (2 * m + 1), x ≤ fib (m + 2) ∨ ∀ s, fib s ≠ x) ∧
  a (2 * m) = fib (m + 1) + 2 * m * fib m ∧
  a (2 * m + 1) = fib (m + 2)

lemma inv_all (m : ℕ) (hm : 4 ≤ m) : InvA m := by
  induction m, hm using le_induction with
  | base =>
    have a_eq_of (n : ℕ) (l : List ℕ) (x0 k0 : ℕ) (h : firstTerms n = l) (hmem : x0 ∉ l)
        (hsum : l.sum + x0 = (l.length + 1) * fib k0)
        (hmin : ∀ x < x0, ∀ k < k0, x ∉ l → l.sum + x ≠ (l.length + 1) * fib k) : a (n + 1) = x0 := by
      rw [show a (n + 1) = nextTerm (firstTerms n) from rfl, h]
      refine nextTerm_eq l x0 hmem ⟨k0, hsum⟩ fun x hx hxl k hk => hmin x hx k ?_ hxl hk
      by_contra hc; have := Nat.mul_le_mul_left (l.length + 1) (Nat.fib_mono (Nat.le_of_not_lt hc)); omega
    have ft (n : ℕ) (l : List ℕ) (x0 : ℕ) (h : firstTerms n = l) (hx : a (n + 1) = x0) :
        firstTerms (n + 1) = l ++ [x0] := by rw [show firstTerms (n + 1) = firstTerms n ++ [a (n + 1)] from rfl, h, hx]
    have h0 : firstTerms 0 = [] := rfl
    have a1 : a 1 = 0 := a_eq_of 0 [] 0 0 h0 (by decide) (by decide) (by decide)
    have h1 := ft 0 [] 0 h0 a1
    have a2 : a 2 = 2 := a_eq_of 1 [0] 2 1 h1 (by decide) (by decide) (by decide)
    have h2 := ft 1 [0] 2 h1 a2
    have a3 : a 3 = 1 := a_eq_of 2 [0, 2] 1 1 h2 (by decide) (by decide) (by decide)
    have h3 := ft 2 [0, 2] 1 h2 a3
    have a4 : a 4 = 5 := a_eq_of 3 [0, 2, 1] 5 3 h3 (by decide) (by decide) (by decide)
    have h4 := ft 3 [0, 2, 1] 5 h3 a4
    have a5 : a 5 = 7 := a_eq_of 4 [0, 2, 1, 5] 7 4 h4 (by decide) (by decide) (by decide)
    have h5 := ft 4 [0, 2, 1, 5] 7 h4 a5
    have a6 : a 6 = 3 := a_eq_of 5 [0, 2, 1, 5, 7] 3 4 h5 (by decide) (by decide) (by decide)
    have h6 := ft 5 [0, 2, 1, 5, 7] 3 h5 a6
    have a7 : a 7 = 17 := a_eq_of 6 [0, 2, 1, 5, 7, 3] 17 5 h6 (by decide) (by decide) (by decide)
    have h7 := ft 6 [0, 2, 1, 5, 7, 3] 17 h6 a7
    have a8 : a 8 = 29 := a_eq_of 7 [0, 2, 1, 5, 7, 3, 17] 29 6 h7 (by decide) (by decide) (by decide)
    have h8 := ft 7 [0, 2, 1, 5, 7, 3, 17] 29 h7 a8
    have a9 : a 9 = 8 := a_eq_of 8 [0, 2, 1, 5, 7, 3, 17, 29] 8 6 h8 (by decide) (by decide) (by decide)
    have h9 := ft 8 [0, 2, 1, 5, 7, 3, 17, 29] 8 h8 a9
    refine ⟨by rw [h9]; decide, by rw [h9]; decide, by rw [h9]; decide, ?_, by rw [a8]; decide, by rw [a9]; decide⟩
    rw [h9]; intro x hx
    rcases (by decide : ∀ y ∈ ([0, 2, 1, 5, 7, 3, 17, 29, 8] : List ℕ), y ≤ fib 6 ∨ y = 7 ∨ y = 17 ∨ y = 29) x hx with h | rfl | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (not_fib_of 7 6 (by decide) (by decide))
    · exact Or.inr (not_fib_of 17 8 (by decide) (by decide))
    · exact Or.inr (not_fib_of 29 9 (by decide) (by decide))
  | succ m hm ih =>
    obtain ⟨hsum, hmemF, hlt, hfib, -, -⟩ := ih
    have hlen := ft_length (2 * m + 1)
    have hF0 : 0 < fib m := fib_pos.mpr (by omega)
    have hF1 : 0 < fib (m + 1) := fib_pos.mpr (by omega)
    have hF2 : fib (m + 2) = fib m + fib (m + 1) := fib_add_two
    have hF3 : fib (m + 3) = fib (m + 1) + fib (m + 2) := fib_add_two
    have hle1 : fib (m + 1) ≤ 2 * fib m := by
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      have : fib (j + 2) = fib j + fib (j + 1) := fib_add_two; have := fib_mono (show j ≤ j + 1 by omega)
      show fib (j + 2) ≤ 2 * fib (j + 1); omega
    have hle2 : fib (m + 2) ≤ 2 * fib (m + 1) := by have := fib_mono (show m ≤ m + 1 by omega); omega
    have hm0 := mul_le_mul_right (fib m) hm; have hm1 := mul_le_mul_right (fib (m + 1)) hm
    have hE : a (2 * m + 2) = fib (m + 2) + 2 * (m + 1) * fib (m + 1) := by
      refine nextTerm_eq _ _ (fun hx => lt_irrefl _ (hlt _ hx)) ⟨m + 3, by rw [hsum, hlen, hF3]; ring⟩ ?_
      intro x hx hxl k hk; rw [hsum, hlen] at hk
      rcases (show k ≤ m + 1 ∨ k = m + 2 ∨ m + 3 ≤ k by omega) with hk1 | rfl | hk3
      · have := mul_le_mul_left (2 * m + 1 + 1) (fib_mono hk1); rw [hF2] at hk; linarith
      · exact hxl ((show x = fib (m + 2) by linarith) ▸ hmemF)
      · have := mul_le_mul_left (2 * m + 1 + 1) (fib_mono hk3); rw [hF3] at this; linarith
    have hpre2 : firstTerms (2 * m + 2) = firstTerms (2 * m + 1) ++ [fib (m + 2) + 2 * (m + 1) * fib (m + 1)] := by
      rw [← hE]; rfl
    have hsum2 : (firstTerms (2 * m + 2)).sum = (2 * m + 2) * fib (m + 3) := by
      rw [hpre2, List.sum_append, hsum, List.sum_singleton, hF3]; ring
    have hlen2 := ft_length (2 * m + 2)
    have hnot : fib (m + 3) ∉ firstTerms (2 * m + 2) := by
      rw [hpre2, mem_append, mem_singleton]; rintro (hx | hx)
      · rcases hfib _ hx with h1 | h1
        · have := fib_lt_fib_succ (n := m + 2) (by omega); omega
        · exact h1 (m + 3) rfl
      · exact not_fib_E (m + 1) (by omega) (m + 3) hx
    have hO : a (2 * m + 3) = fib (m + 3) := by
      refine nextTerm_eq _ _ hnot ⟨m + 3, by rw [hsum2, hlen2]; ring⟩ fun x hx _ k hk => ?_
      rw [hsum2, hlen2] at hk
      rcases (show k ≤ m + 2 ∨ m + 3 ≤ k by omega) with hk1 | hk3
      · have := mul_le_mul_left (2 * m + 2 + 1) (fib_mono hk1); rw [hF3] at hk; linarith
      · have := mul_le_mul_left (2 * m + 2 + 1) (fib_mono hk3); linarith
    have hpre3 : firstTerms (2 * m + 3) = firstTerms (2 * m + 2) ++ [fib (m + 3)] := by rw [← hO]; rfl
    change (firstTerms (2 * m + 3)).sum = (2 * m + 3) * fib (m + 3) ∧
      fib (m + 3) ∈ firstTerms (2 * m + 3) ∧
      (∀ x ∈ firstTerms (2 * m + 3), x < fib (m + 3) + 2 * (m + 2) * fib (m + 2)) ∧
      (∀ x ∈ firstTerms (2 * m + 3), x ≤ fib (m + 3) ∨ ∀ s, fib s ≠ x) ∧
      a (2 * m + 2) = fib (m + 2) + 2 * (m + 1) * fib (m + 1) ∧
      a (2 * m + 3) = fib (m + 3)
    refine ⟨by rw [hpre3, List.sum_append, hsum2, List.sum_singleton]; ring,
      by rw [hpre3, mem_append, mem_singleton]; exact Or.inr rfl, ?_, ?_, hE, hO⟩
    · intro x hx; simp only [hpre3, hpre2, mem_append, mem_singleton] at hx
      have := Nat.mul_le_mul (show m + 1 ≤ m + 2 by omega) (fib_le_fib_succ (n := m + 1))
      rcases hx with (hx | rfl) | rfl
      · linarith [hlt x hx]
      · linarith
      · have := mul_le_mul_right (fib (m + 2)) (show 4 ≤ 2 * (m + 2) by omega); have : 0 < fib (m + 2) := fib_pos.mpr (by omega); omega
    · intro x hx; simp only [hpre3, hpre2, mem_append, mem_singleton] at hx
      rcases hx with (hx | rfl) | rfl
      · rcases hfib x hx with h1 | h1
        · exact Or.inl (h1.trans fib_le_fib_succ)
        · exact Or.inr h1
      · exact Or.inr (not_fib_E (m + 1) (by omega))
      · exact Or.inl le_rfl

end OMA.A249265Proof

open Nat OMA.S_oeis_a249265 OMA.A249265Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a249265.main := fun n hn => by
  have aE {m n : ℕ} (hm : 4 ≤ m) (h : n = 2 * m) : a n = fib (m + 1) + 2 * m * fib m := h ▸ (inv_all m hm).2.2.2.2.1
  have aO {m n : ℕ} (hm : 4 ≤ m) (h : n = 2 * m + 1) : a n = fib (m + 2) := h ▸ (inv_all m hm).2.2.2.2.2
  obtain ⟨p, rfl | rfl⟩ : ∃ p, n = 2 * p + 16 ∨ n = 2 * p + 17 := ⟨(n - 16) / 2, by omega⟩
  · rw [aE (m := p + 8) (by omega) (by omega), aE (m := p + 7) (by omega) (by omega),
      aE (m := p + 6) (by omega) (by omega), aE (m := p + 5) (by omega) (by omega), aE (m := p + 4) (by omega) (by omega)]
    have h6 : fib (p + 6) = fib (p + 4) + fib (p + 5) := fib_add_two
    have h7 : fib (p + 7) = fib (p + 5) + fib (p + 6) := fib_add_two
    have h8 : fib (p + 8) = fib (p + 6) + fib (p + 7) := fib_add_two
    have h9 : fib (p + 9) = fib (p + 7) + fib (p + 8) := fib_add_two
    rw [h9, h8, h7, h6]; push_cast; ring
  · rw [aO (m := p + 8) (by omega) (by omega), aO (m := p + 7) (by omega) (by omega),
      aO (m := p + 6) (by omega) (by omega), aO (m := p + 5) (by omega) (by omega), aO (m := p + 4) (by omega) (by omega)]
    have h8 : fib (p + 8) = fib (p + 6) + fib (p + 7) := fib_add_two
    have h9 : fib (p + 9) = fib (p + 7) + fib (p + 8) := fib_add_two
    have h10 : fib (p + 10) = fib (p + 8) + fib (p + 9) := fib_add_two
    rw [h10, h9, h8]; push_cast; ring

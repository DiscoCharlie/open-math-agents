import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H1_R1_H2_R1

/-!
Proof of `ComplexityTheory.P_eq_BPP.R1.H1.R1.H1.R1.H2.R1.H1`.

1. **Constant-polynomial evaluation**: `p.natDegree = 0` implies `p = Polynomial.C (p.coeff 0)`
   via `Polynomial.eq_C_of_natDegree_eq_zero`, so `p.eval n = p.eval 0` for all `n`.
2. **Binary enumeration bijection**: the map `i ↦ (fun j : Fin c => i.testBit j.val)` is a
   bijection from `Finset.range (2 ^ c)` to `Fin c → Bool`, with inverse
   `r ↦ ∑ j : Fin c, if r j then 2 ^ j.val else 0`. Restricting to elements satisfying
   `P (List.ofFn _) = true` yields equality of filter cardinalities via `Finset.card_bij`.
-/

namespace OMA.P_ComplexityTheory_P_eq_BPP_R1_H1_R1_H1_R1_H2_R1_H1

open Finset

private lemma bits_to_nat_lt (c : ℕ) (r : Fin c → Bool) :
    (∑ j : Fin c, if r j then 2 ^ j.val else 0) < 2 ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Fin.sum_univ_castSucc, pow_succ]
    have hlt := ih (fun j => r j.castSucc)
    have hlast : (if r (Fin.last c) then 2 ^ (Fin.last c).val else 0) ≤ 2 ^ c := by
      split_ifs <;> simp
    simp only [Fin.val_castSucc]
    omega

private lemma testBit_bits_to_nat (c : ℕ) (r : Fin c → Bool) (k : Fin c) :
    (∑ j : Fin c, if r j then 2 ^ j.val else 0).testBit k.val = r k := by
  induction c with
  | zero => exact k.elim0
  | succ c ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    set low := ∑ j : Fin c, if r j.castSucc then 2 ^ j.val else 0
    have hlow : low < 2 ^ c := bits_to_nat_lt c (fun j => r j.castSucc)
    cases k using Fin.lastCases with
    | last =>
      simp only [Fin.val_last]
      by_cases hr : r (Fin.last c) = true
      · rw [if_pos hr, hr, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (low + 2 ^ c) / 2 ^ c = 1 := by
          have h1 : low / 2 ^ c = 0 := Nat.div_eq_of_lt hlow
          rw [Nat.add_div_right _ (by positivity), h1]
        rw [hdiv]; decide
      · have hr' : r (Fin.last c) = false := Bool.eq_false_iff.mpr hr
        rw [if_neg hr, hr', add_zero, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : low / 2 ^ c = 0 := Nat.div_eq_of_lt hlow
        rw [hdiv]; decide
    | cast j =>
      simp only [Fin.val_castSucc]
      have hdiv_pow : 2 ^ j.val ∣ 2 ^ c := Nat.pow_dvd_pow 2 j.isLt.le
      have hq_even : 2 ∣ 2 ^ c / 2 ^ j.val := by
        have hlt : 1 ≤ c - j.val := by omega
        rw [Nat.pow_div j.isLt.le (by decide)]
        exact dvd_pow_self 2 (by omega)
      have hbit : (low + (if r (Fin.last c) then 2 ^ c else 0)).testBit j.val = low.testBit j.val := by
        split_ifs
        · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          rw [Nat.add_div_of_dvd_left hdiv_pow]
          obtain ⟨t, ht⟩ := hq_even
          rw [ht]
          have hmod : (low / 2 ^ j.val + 2 * t) % 2 = (low / 2 ^ j.val) % 2 := by omega
          rw [hmod]
        · simp
      rw [hbit]
      exact ih (fun i => r i.castSucc) j

private lemma binary_enum_card_eq (c : ℕ) (P : List Bool → Bool) :
    ((Finset.range (2 ^ c)).filter
      (fun i => P (List.ofFn fun j : Fin c => i.testBit j.val) = true)).card =
    (Finset.univ.filter (fun r : Fin c → Bool => P (List.ofFn r) = true)).card := by
  refine Finset.card_bij (fun i _ => fun j : Fin c => i.testBit j.val) ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_range, mem_univ, true_and] at hi ⊢
    exact hi.2
  · intro i₁ hi₁ i₂ hi₂ hEq
    simp only [mem_filter, mem_range] at hi₁ hi₂
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < c
    · exact congrFun hEq ⟨k, hk⟩
    · have h1 : i₁.testBit k = false :=
        Nat.testBit_eq_false_of_lt (hi₁.1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have h2 : i₂.testBit k = false :=
        Nat.testBit_eq_false_of_lt (hi₂.1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [h1, h2]
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr
    let i := ∑ j : Fin c, if r j then 2 ^ j.val else 0
    have htest : (fun j : Fin c => i.testBit j.val) = r := by
      funext j
      exact testBit_bits_to_nat c r j
    refine ⟨i, ?_, htest⟩
    simp only [mem_filter, mem_range]
    refine ⟨bits_to_nat_lt c r, ?_⟩
    rwa [htest]

end OMA.P_ComplexityTheory_P_eq_BPP_R1_H1_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H1_R1_H2_R1.H1 := by
  refine ⟨fun p hdeg n => ?_,
    OMA.P_ComplexityTheory_P_eq_BPP_R1_H1_R1_H1_R1_H2_R1_H1.binary_enum_card_eq⟩
  have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  rw [hC, Polynomial.eval_C, Polynomial.eval_C]

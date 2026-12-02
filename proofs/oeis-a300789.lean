import OMAStatements.S_oeis_a300789
import Mathlib

namespace OMA.P_oeis_a300789
open OMA.S_oeis_a300789 Finset

def cellsF (k : ℕ) (r : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (range k).biUnion fun i => (range (r i)).image fun j => (i, j)

lemma mem_cellsF {k : ℕ} {r : ℕ → ℕ} {c : ℕ × ℕ} : c ∈ cellsF k r ↔ c.1 < k ∧ c.2 < r c.1 := by
  obtain ⟨a, b⟩ := c; simp only [cellsF, mem_biUnion, mem_range, mem_image, Prod.mk.injEq]
  exact ⟨fun ⟨_, hi, _, hj, h1, h2⟩ => h1 ▸ h2 ▸ ⟨hi, hj⟩, fun ⟨h1, h2⟩ => ⟨a, h1, b, h2, rfl, rfl⟩⟩

def w (c : ℕ × ℕ) : ℤ := (-1) ^ (c.1 + c.2)
def sgn (k : ℕ) (r : ℕ → ℕ) : ℤ := ∑ i ∈ range k, (-1) ^ i * (if Odd (r i) then 1 else 0)

lemma sum_w (k : ℕ) (r : ℕ → ℕ) : ∑ c ∈ cellsF k r, w c = sgn k r := by
  have alt (n : ℕ) : ∑ j ∈ range n, ((-1 : ℤ) ^ j) = if Odd n then 1 else 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      rcases Nat.even_or_odd n with h | h
      · rw [if_neg (Nat.not_odd_iff_even.mpr h), if_pos h.add_one, h.neg_one_pow]; ring
      · rw [if_pos h, if_neg (Nat.not_odd_iff_even.mpr h.add_one), h.neg_one_pow]; ring
  unfold cellsF sgn
  rw [sum_biUnion]
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_image (fun x _ y _ h => by simpa using h)]; simp only [w, pow_add]; rw [← mul_sum, alt]
  · intro i _ i' _ hne; rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2; simp only [mem_image] at h1 h2
    obtain ⟨j, _, rfl⟩ := h1; obtain ⟨j', _, h⟩ := h2; exact hne (Prod.mk.inj h).1.symm

lemma adj_ne {c d : ℕ × ℕ} (h : Adjacent c d) : c ≠ d := by
  obtain ⟨a, b⟩ := c; obtain ⟨a', b'⟩ := d; simp only [Adjacent] at h; intro e; simp at e; omega

lemma adj_w {c d : ℕ × ℕ} (h : Adjacent c d) : w c + w d = 0 := by
  obtain ⟨a, b⟩ := c; obtain ⟨a', b'⟩ := d; simp only [Adjacent, w] at h ⊢
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · rw [← add_assoc, pow_succ]; ring
  · rw [← add_assoc, pow_succ]; ring
  · rw [add_right_comm, pow_succ]; ring
  · rw [add_right_comm, pow_succ]; ring

lemma step (k : ℕ) (r r' : ℕ → ℕ) (p q : ℕ × ℕ) (hpq : Adjacent p q)
    (mem : ∀ c, c ∈ cellsF k r ↔ (c ∈ cellsF k r' ∨ c = p ∨ c = q))
    (hp : p ∉ cellsF k r') (hq : q ∉ cellsF k r') :
    (cellsF k r).card = (cellsF k r').card + 2 ∧ sgn k r = sgn k r' ∧
    ((∃ f : ℕ × ℕ → ℕ × ℕ, ∀ c ∈ cellsF k r', f c ∈ cellsF k r' ∧ f (f c) = c ∧ Adjacent c (f c))
     → ∃ f : ℕ × ℕ → ℕ × ℕ, ∀ c ∈ cellsF k r, f c ∈ cellsF k r ∧ f (f c) = c ∧ Adjacent c (f c)) := by
  have hne : p ≠ q := adj_ne hpq
  have hset : cellsF k r = insert p (insert q (cellsF k r')) := by ext c; rw [mem, mem_insert, mem_insert]; tauto
  have hp' : p ∉ insert q (cellsF k r') := by rw [mem_insert]; push Not; exact ⟨hne, hp⟩
  refine ⟨by rw [hset, card_insert_of_notMem hp', card_insert_of_notMem hq],
    by rw [← sum_w, ← sum_w, hset, sum_insert hp', sum_insert hq, ← add_assoc, adj_w hpq, zero_add], ?_⟩
  rintro ⟨f, hf⟩
  have hqp : Adjacent q p := by obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := q; simp only [Adjacent] at hpq ⊢; omega
  refine ⟨fun c => if c = p then q else if c = q then p else f c, fun c hc => ?_⟩
  rw [mem] at hc
  by_cases h1 : c = p
  · subst h1; simp [mem, hpq]
  by_cases h2 : c = q
  · subst h2; simp [mem, Ne.symm hne, hqp]
  obtain ⟨m1, m2, m3⟩ := hf c (by tauto)
  simp only [h1, h2, show f c ≠ p from fun e => hp (e ▸ m1), show f c ≠ q from fun e => hq (e ▸ m1), if_false, m2]
  exact ⟨(mem _).2 (Or.inl m1), trivial, m3⟩

lemma tileable_of_sgn (k : ℕ) : ∀ N : ℕ, ∀ r : ℕ → ℕ, (cellsF k r).card ≤ N → Antitone r →
    (∀ i, k ≤ i → r i = 0) → sgn k r = 0 →
    ∃ f : ℕ × ℕ → ℕ × ℕ, ∀ c ∈ cellsF k r, f c ∈ cellsF k r ∧ f (f c) = c ∧ Adjacent c (f c) := fun N => by
  induction N with
  | zero =>
    intro r hN _ _ _; refine ⟨id, fun c hc => ?_⟩
    rw [card_eq_zero.1 (Nat.le_zero.1 hN)] at hc; simp at hc
  | succ N ih =>
    intro r hN hanti hk hS
    by_cases hpos : r 0 = 0
    · refine ⟨id, fun c hc => ?_⟩; rw [mem_cellsF] at hc; have := hanti (Nat.zero_le c.1); omega
    have hrem : (∃ i, r (i + 1) + 2 ≤ r i) ∨ (∃ i, r i = r (i + 1) ∧ r (i + 2) < r (i + 1)) := by
      by_contra hcon; push Not at hcon; obtain ⟨h1, h2⟩ := hcon
      have hstair : ∀ i, r i = r 0 - i := fun i => by
        induction i with
        | zero => simp
        | succ i ih =>
          have := h1 i; have := hanti (show i ≤ i + 1 by omega)
          by_cases hz : r i = 0
          · omega
          by_cases he : r i = r (i + 1)
          · exfalso
            have hkey : ∀ t, r (i + t) = r (i + t + 1) := fun t => by
              induction t with
              | zero => simpa using he
              | succ t iht =>
                have := h2 (i + t) iht; have := hanti (show i + t + 1 ≤ i + t + 2 by omega)
                rw [show i + (t + 1) = i + t + 1 by ring, show i + t + 1 + 1 = i + t + 2 by ring]; omega
            have hc : ∀ t, r (i + t) = r i := fun t => by
              induction t with | zero => rfl | succ t iht => rw [← iht, hkey t]; rfl
            have := hc k; rw [hk (i + k) (by omega)] at this; omega
          · omega
      set m := r 0
      have hmk : m ≤ k := by by_contra hc; have := hk k le_rfl; rw [hstair k] at this; omega
      have hsplit : sgn k r = sgn m (fun i => m - i) := by
        unfold sgn; rw [show k = m + (k - m) by omega, sum_range_add]
        have hz : (∑ x ∈ range (k - m), (-1 : ℤ) ^ (m + x) * if Odd (r (m + x)) then 1 else 0) = 0 :=
          sum_eq_zero fun x _ => by rw [hstair (m + x), show m - (m + x) = 0 by omega]; simp
        rw [hz, add_zero]
        exact sum_congr rfl fun i _ => by rw [hstair i]
      have h' : (-1 : ℤ) ^ (m - 1) * ∑ i ∈ range m, (-1) ^ i * (if Odd (m - i) then 1 else 0) = 0 := by
        rw [← sgn, ← hsplit, hS, mul_zero]
      rw [mul_sum] at h'
      have hterm : ∀ i ∈ range m, (-1 : ℤ) ^ (m - 1) * ((-1) ^ i * (if Odd (m - i) then 1 else 0)) =
          if Odd (m - i) then 1 else 0 := fun i hi => by
        rw [mem_range] at hi; split_ifs with ho
        · obtain ⟨t, ht⟩ := ho
          rw [show m - 1 = 2 * t + i by omega, pow_add, pow_mul]; simp only [neg_one_sq, one_pow, one_mul, mul_one]
          rw [← pow_add, ← two_mul, pow_mul]; simp
        · simp
      rw [sum_congr rfl hterm] at h'
      have := (sum_eq_zero_iff_of_nonneg fun i _ => by split_ifs <;> norm_num).1 h' (m - 1) (mem_range.mpr (by omega))
      rw [if_pos (by rw [show m - (m - 1) = 1 by omega]; exact odd_one)] at this; exact one_ne_zero this
    rcases hrem with ⟨i, hi⟩ | ⟨i, hi1, hi2⟩
    · have hik : i < k := by by_contra hc; have := hk i (by omega); omega
      set r' : ℕ → ℕ := fun j => if j = i then r i - 2 else r j
      have hanti' : Antitone r' := antitone_nat_of_succ_le fun n => by
        have := hanti (show n ≤ n + 1 by omega); simp only [r']; split_ifs <;> subst_vars <;> omega
      have hk' : ∀ j, k ≤ j → r' j = 0 := fun j hj => by simp only [r']; split_ifs <;> [omega; exact hk j hj]
      obtain ⟨hcard, hsgn, hext⟩ := step k r r' (i, r i - 2) (i, r i - 1)
        (Or.inl ⟨rfl, Or.inl (by dsimp; omega)⟩)
        (fun ⟨a, b⟩ => by simp only [mem_cellsF, r', Prod.mk.injEq]; split_ifs <;> subst_vars <;> omega)
        (by simp [mem_cellsF, r'] <;> intros <;> omega) (by simp [mem_cellsF, r'] <;> intros <;> omega)
      exact hext (ih r' (by omega) hanti' hk' (hsgn ▸ hS))
    · have hik : i + 1 < k := by by_contra hc; have := hk (i + 1) (by omega); omega
      set r' : ℕ → ℕ := fun j => if j = i ∨ j = i + 1 then r j - 1 else r j
      have hanti' : Antitone r' := antitone_nat_of_succ_le fun n => by
        have := hanti (show n ≤ n + 1 by omega)
        by_cases h0 : n + 1 = i
        · subst h0; have e : ¬ n = n + 1 + 1 := (by omega); simp [r', e]; omega
        by_cases h1 : n = i
        · subst h1; simp [r']; omega
        by_cases h2 : n = i + 1
        · subst h2; have e : ¬ i + 1 + 1 = i := (by omega); have h4 : r (i + 1 + 1) = r (i + 2) := rfl; simp [r', e]; omega
        have e1 : ¬ n + 1 = i + 1 := by omega
        simp only [r', h0, h1, h2, e1, or_false, false_or, if_false]; exact this
      have hk' : ∀ j, k ≤ j → r' j = 0 := fun j hj => by simp only [r']; split_ifs <;> [omega; exact hk j hj]
      obtain ⟨hcard, hsgn, hext⟩ := step k r r' (i, r i - 1) (i + 1, r i - 1)
        (Or.inr ⟨rfl, Or.inl rfl⟩)
        (fun ⟨a, b⟩ => by
          simp only [mem_cellsF, r', Prod.mk.injEq]
          split_ifs with h
          · rcases h with rfl | rfl <;> omega
          · omega)
        (by simp [mem_cellsF, r'] <;> intros <;> omega) (by simp [mem_cellsF, r'] <;> intros <;> omega)
      exact hext (ih r' (by omega) hanti' hk' (hsgn ▸ hS))

theorem tileable_iff (y : List ℕ) (hy : IsPartition y) : DominoTileable (youngDiagram y) ↔ OddPartsBalanced y := by
  have hbal : sgn y.length (fun i => y.getD i 0) = 0 ↔ OddPartsBalanced y := by
    unfold sgn OddPartsBalanced
    have key (s : Finset ℕ) : ∑ i ∈ s, (-1 : ℤ) ^ i * (if Odd (y.getD i 0) then 1 else 0) =
        ((s.filter fun i => Odd (y.getD i 0) ∧ Odd (i + 1)).card : ℤ) -
        ((s.filter fun i => Odd (y.getD i 0) ∧ Even (i + 1)).card : ℤ) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [sum_insert ha, ih, filter_insert, filter_insert]
        by_cases ho : Odd (y.getD a 0)
        · rcases Nat.even_or_odd a with he | he
          · simp only [ho, he.add_one, Nat.not_even_iff_odd.mpr he.add_one, and_false, and_true, if_false, if_true, he.neg_one_pow]
            rw [card_insert_of_notMem (by simp [ha])]; push_cast; ring
          · simp only [ho, he.add_one, Nat.not_odd_iff_even.mpr he.add_one, and_false, and_true, if_false, if_true, he.neg_one_pow]
            rw [card_insert_of_notMem (by simp [ha])]; push_cast; ring
        · simp only [ho, false_and, if_false, mul_zero, zero_add]
    rw [key]; exact ⟨fun h => by exact_mod_cast (sub_eq_zero.1 h).symm, fun h => by rw [h]; ring⟩
  have hyq (c : ℕ × ℕ) : c ∈ youngDiagram y ↔ c ∈ cellsF y.length (fun i => y.getD i 0) := by rw [mem_cellsF]; rfl
  rw [← hbal]
  refine ⟨fun ⟨f, hf⟩ => ?_, fun h => ?_⟩
  · rw [← sum_w]
    exact sum_involution (fun c _ => f c) (fun c hc => adj_w (hf c ((hyq c).2 hc)).2.2)
      (fun c hc _ => (adj_ne (hf c ((hyq c).2 hc)).2.2).symm) (fun c hc => (hyq _).1 (hf c ((hyq c).2 hc)).1)
      (fun c hc => (hf c ((hyq c).2 hc)).2.1)
  · have hanti : Antitone (fun i => y.getD i 0) := fun a b hab => by
      dsimp only
      by_cases hb : b < y.length
      · have ha : a < y.length := by omega
        rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
        rcases Nat.lt_or_eq_of_le hab with h | rfl
        · exact List.pairwise_iff_getElem.1 hy.1 a b ha hb h
        · rfl
      · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
    obtain ⟨f, hf⟩ := tileable_of_sgn y.length _ _ le_rfl hanti (fun i hi => List.getD_eq_default _ _ hi) h
    exact ⟨f, fun c hc => ⟨(hyq _).2 (hf c ((hyq c).1 hc)).1, (hf c ((hyq c).1 hc)).2⟩⟩

end OMA.P_oeis_a300789

theorem OMA.solution : type_of% @OMA.S_oeis_a300789.main := by
  ext n; simp only [OMA.S_oeis_a300789.A300789, Set.mem_ofPred_eq]
  exact ⟨fun ⟨y, hy, hn, ht⟩ => ⟨y, hy, hn, (OMA.P_oeis_a300789.tileable_iff y hy).1 ht⟩,
    fun ⟨y, hy, hn, ht⟩ => ⟨y, hy, hn, (OMA.P_oeis_a300789.tileable_iff y hy).2 ht⟩⟩

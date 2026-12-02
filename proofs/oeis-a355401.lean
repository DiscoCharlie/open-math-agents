import OMAStatements.S_oeis_a355401

namespace OMA.P_a355401
open OMA.S_oeis_a355401 Finset

def Mg (x : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 0
  | n + 1, k + 1 => Mg x n k + x (k + 1) * Mg x n (k + 1)

def Jg (x : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, 0 => 1 | 0, _ + 1 => 0 | m + 1, 0 => -(x m * Jg x m 0)
  | m + 1, i + 1 => Jg x m i - x m * Jg x m (i + 1)

def Hg (x : ℕ → ℤ) (a : ℕ) : ℕ → ℕ → ℤ
  | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 1
  | k + 1, m + 1 => Hg x a k (m + 1) + x (a + k) * Hg x a (k + 1) m

lemma Jg_lt (x : ℕ → ℤ) : ∀ m i, m < i → Jg x m i = 0
  | 0, 0, h => by omega | 0, _ + 1, _ => rfl | _ + 1, 0, h => by omega
  | m + 1, i + 1, h => by rw [Jg, Jg_lt x m i (by omega), Jg_lt x m (i + 1) (by omega)]; ring

lemma Mg_lt (x : ℕ → ℤ) : ∀ n k, n < k → Mg x n k = 0
  | 0, 0, h => by omega | 0, _ + 1, _ => rfl | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by rw [Mg, Mg_lt x n k (by omega), Mg_lt x n (k + 1) (by omega)]; ring

lemma Jg_row (x : ℕ → ℤ) (m : ℕ) (v : ℕ → ℤ) :
    ∑ i ∈ range (m + 2), Jg x (m + 1) i * v i = ∑ i ∈ range (m + 1), Jg x m i * v (i + 1) - x m * ∑ i ∈ range (m + 1), Jg x m i * v i := by
  have h1 : ∑ i ∈ range (m + 1), Jg x m (i + 1) * v (i + 1) = ∑ i ∈ range m, Jg x m (i + 1) * v (i + 1) := by
    rw [sum_range_succ, Jg_lt x m (m + 1) (by omega)]; ring
  have h3 : ∑ i ∈ range (m + 1), Jg x (m + 1) (i + 1) * v (i + 1) =
      ∑ i ∈ range (m + 1), Jg x m i * v (i + 1) - x m * ∑ i ∈ range (m + 1), Jg x m (i + 1) * v (i + 1) := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by rw [Jg]; ring
  rw [sum_range_succ', h3, h1, sum_range_succ' (fun i => Jg x m i * v i) m, Jg]; ring

lemma Jg_Mg (x : ℕ → ℤ) (hx : x 0 = 0) : ∀ m k, ∑ i ∈ range (m + 1), Jg x m i * Mg x i k = if m = k then 1 else 0
  | 0, k => by cases k <;> simp [Jg, Mg]
  | m + 1, k => by
    rw [Jg_row x m (fun i => Mg x i k)]
    cases k with
    | zero =>
      rw [sum_eq_zero fun _ _ => by rw [Mg]; ring, Jg_Mg x hx m 0]
      by_cases hm : m = 0
      · subst hm; simp [hx]
      · simp [hm]
    | succ k =>
      have h0 : ∑ i ∈ range (m + 1), Jg x m i * Mg x (i + 1) (k + 1) =
          ∑ i ∈ range (m + 1), Jg x m i * Mg x i k + x (k + 1) * ∑ i ∈ range (m + 1), Jg x m i * Mg x i (k + 1) := by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by rw [Mg]; ring
      rw [h0, Jg_Mg x hx m k, Jg_Mg x hx m (k + 1)]
      by_cases h1 : m = k; · subst h1; simp
      by_cases h2 : m = k + 1; · subst h2; simp
      simp [h1, h2]

lemma Hg_bot (x : ℕ → ℤ) (a : ℕ) : ∀ k j, Hg x a (k + 1) (j + 1) = Hg x (a + 1) k (j + 1) + x a * Hg x a (k + 1) j := fun k => by
  induction k with
  | zero => intro j; simp [Hg]
  | succ k ih =>
    intro j; have e : a + 1 + k = a + (k + 1) := by omega
    induction j with
    | zero =>
      have e1 : Hg x a (k + 2) 1 = Hg x a (k + 1) 1 + x (a + (k + 1)) * 1 := by rw [Hg, Hg]
      have e2 := ih 0; rw [show Hg x a (k + 1) 0 = 1 by rw [Hg]] at e2
      have e3 : Hg x (a + 1) (k + 1) 1 = Hg x (a + 1) k 1 + x (a + (k + 1)) * 1 := by rw [Hg, Hg, e]
      rw [show Hg x a (k + 2) 0 = 1 by rw [Hg]]; linear_combination e1 + e2 - e3
    | succ j ihj =>
      have e1 : Hg x a (k + 2) (j + 2) = Hg x a (k + 1) (j + 2) + x (a + (k + 1)) * Hg x a (k + 2) (j + 1) := by rw [Hg]
      have e2 := ih (j + 1)
      have e3 : Hg x (a + 1) (k + 1) (j + 2) = Hg x (a + 1) k (j + 2) + x (a + (k + 1)) * Hg x (a + 1) (k + 1) (j + 1) := by rw [Hg, e]
      have e4 : Hg x a (k + 2) (j + 1) = Hg x a (k + 1) (j + 1) + x (a + (k + 1)) * Hg x a (k + 2) j := by rw [Hg]
      linear_combination e1 + e2 - e3 + x (a + (k + 1)) * ihj - x a * e4

lemma Mg_Hg (x : ℕ → ℤ) (hx : x 0 = 0) : ∀ k j, Mg x (k + j) k = Hg x 0 (k + 1) j := fun k => by
  induction k with
  | zero => intro j; induction j with | zero => simp [Mg, Hg] | succ j _ => simp [Mg, Hg, hx]
  | succ k ih =>
    intro j; induction j with
    | zero => have e1 := ih 0; simp only [add_zero, Hg] at e1 ⊢; rw [Mg, Mg_lt x k (k + 1) (by omega), e1]; ring
    | succ j ihj =>
      have e1 : Mg x (k + 1 + (j + 1)) (k + 1) = Mg x (k + (j + 1)) k + x (k + 1) * Mg x (k + 1 + j) (k + 1) := by
        show Mg x (k + 1 + j + 1) (k + 1) = _; rw [Mg, show k + 1 + j = k + (j + 1) by omega]
      rw [e1, ih (j + 1), ihj]; (conv_rhs => rw [Hg]); simp

lemma conv (x : ℕ → ℤ) (hx : x 0 = 0) : ∀ m k s, ∑ i ∈ range (m + 1), Jg x m i * Mg x (m + k + (i + s)) (m + k) = Hg x m (k + 1) (m + s)
  | 0, k, s => by simpa [Jg] using Mg_Hg x hx k s
  | m + 1, k, s => by
    rw [Jg_row x m (fun i => Mg x (m + 1 + k + (i + s)) (m + 1 + k))]
    have h1 : ∑ i ∈ range (m + 1), Jg x m i * Mg x (m + 1 + k + (i + 1 + s)) (m + 1 + k) = Hg x m (k + 2) (m + (s + 1)) := by
      rw [← conv x hx m (k + 1) (s + 1)]
      exact sum_congr rfl fun i _ => by rw [show m + 1 + k + (i + 1 + s) = m + (k + 1) + (i + (s + 1)) by omega, show m + 1 + k = m + (k + 1) by omega]
    have h2 : ∑ i ∈ range (m + 1), Jg x m i * Mg x (m + 1 + k + (i + s)) (m + 1 + k) = Hg x m (k + 2) (m + s) := by
      rw [← conv x hx m (k + 1) s]; exact sum_congr rfl fun _ _ => by rw [show m + 1 + k = m + (k + 1) by omega]
    rw [h1, h2, show m + 1 + s = m + s + 1 by omega, show m + (s + 1) = m + s + 1 by omega]
    linear_combination Hg_bot x m (k + 1) (m + s)

def xq (q : ℤ) (j : ℕ) : ℤ := if j = 0 then 0 else q ^ (j - 1)

lemma M_Mg (q : ℤ) : ∀ n k, M q n k = Mg (xq q) n k
  | 0, 0 => rfl | 0, _ + 1 => rfl | _ + 1, 0 => rfl
  | n + 1, k + 1 => by rw [M, Mg, M_Mg q n k, M_Mg q n (k + 1)]; simp [xq]

lemma M_self (q : ℤ) : ∀ n, M q n n = 1
  | 0 => rfl | n + 1 => by rw [M, M_self q n, M_Mg q n (n + 1), Mg_lt _ n (n + 1) (by omega)]; ring

lemma Hg_cl (q : ℤ) (a : ℕ) : ∀ k j, Hg (xq q) (a + 1) k j = q ^ (a * j) * M q (k + j) k
  | 0, 0 => by simp [Hg, M]
  | 0, j + 1 => by rw [Hg, show 0 + (j + 1) = j + 1 by omega, M]; ring
  | k + 1, 0 => by rw [Hg, add_zero, M_self]; simp
  | k + 1, j + 1 => by
    rw [Hg, Hg_cl q a k (j + 1), Hg_cl q a (k + 1) j,
      show M q (k + 1 + (j + 1)) (k + 1) = M q (k + (j + 1)) k + q ^ k * M q (k + 1 + j) (k + 1) by
        rw [show k + 1 + (j + 1) = k + 1 + j + 1 by omega, M, show k + 1 + j = k + (j + 1) by omega],
      show xq q (a + 1 + k) = q ^ (a + k) by simp [xq, show a + 1 + k - 1 = a + k by omega]]; ring

lemma second (q : ℤ) (n k : ℕ) (hk : k ≤ n) : T q n k = q ^ ((n - k - 1) * (n - k)) * M q n k := by
  cases k with
  | zero => cases n <;> simp [T, M]
  | succ k =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + k + 1 := ⟨n - (k + 1), by omega⟩
    have hI (i : ℕ) (hi : i ≤ m) : I q m i = Jg (xq q) m i := by
      have hmat : (Matrix.of fun a b : Fin (m + 1) => Jg (xq q) a b) * Mtrunc q (m + 1) = 1 := by
        ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
        have h1 : ∑ j : Fin (m + 1), Jg (xq q) a j * Mtrunc q (m + 1) j b = ∑ j ∈ range (m + 1), Jg (xq q) a j * Mg (xq q) j b := by
          rw [← Fin.sum_univ_eq_sum_range (fun j => Jg (xq q) a j * Mg (xq q) j b) (m + 1)]
          exact sum_congr rfl fun _ _ => by simp [Mtrunc, M_Mg]
        have h2 : ∑ j ∈ range (m + 1), Jg (xq q) a j * Mg (xq q) j b = ∑ j ∈ range ((a : ℕ) + 1), Jg (xq q) a j * Mg (xq q) j b :=
          (sum_subset (fun j hj => mem_range.2 (by have := a.2; have := mem_range.1 hj; omega)) fun j _ hj => by
            simp only [mem_range] at hj; rw [Jg_lt _ _ _ (by omega)]; ring).symm
        change ∑ j : Fin (m + 1), Jg (xq q) a j * Mtrunc q (m + 1) j b = _
        rw [h1, h2, Jg_Mg (xq q) (by simp [xq])]
        by_cases hab : a = b; · subst hab; simp
        · simp [hab, show (a : ℕ) ≠ (b : ℕ) from fun h => hab (Fin.ext h)]
      unfold I; rw [dif_pos hi, Matrix.inv_eq_left_inv hmat]; simp
    have hT : T q (m + k + 1) (k + 1) = Hg (xq q) m (k + 1) m := by
      unfold T; rw [if_neg (by omega), show m + k + 1 - (k + 1) = m by omega, show m + k + 1 - 1 = m + k by omega]
      have hc := conv (xq q) (by simp [xq]) m k 0; simp only [add_zero] at hc; rw [← hc]
      exact sum_congr rfl fun i hi => by rw [hI i (by have := mem_range.1 hi; omega), M_Mg]
    rw [hT]; cases m with
    | zero => rw [Hg, show 0 + k + 1 = k + 1 by omega, M_self]; simp
    | succ a => rw [Hg_cl, show a + 1 + k + 1 - (k + 1) = a + 1 by omega, show k + 1 + (a + 1) = a + 1 + k + 1 by omega]; simp

end OMA.P_a355401

theorem OMA.solution : type_of% @OMA.S_oeis_a355401.main := fun q =>
  ⟨fun n => by
    have h1 : ∀ m, OMA.S_oeis_a355401.M q (m + 1) 1 = 1 := fun m => by
      induction m with | zero => simp [OMA.S_oeis_a355401.M] | succ m ih => rw [OMA.S_oeis_a355401.M, ih, OMA.S_oeis_a355401.M]; ring
    rw [OMA.P_a355401.second q (n + 1) 1 (by omega), h1 n,
      show (n + 1 - 1 - 1) * (n + 1 - 1) = n * n - n by cases n <;> simp [Nat.add_mul]]; ring,
   fun n k hk => OMA.P_a355401.second q n k hk⟩

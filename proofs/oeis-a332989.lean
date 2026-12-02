import OMAStatements.S_oeis_a332989
import Mathlib

namespace OMA.P_a332989
open OMA.S_oeis_a332989

abbrev P := ℤ × ℤ
def rot (p : P) : P := (-p.2, p.1)
def mul (p : P) : P := (3 * p.1 - 2 * p.2, 2 * p.1 + 3 * p.2)
def z : ℕ → P | 0 => (1, 1) | n + 1 => mul (z n)
def Orb (p q : P) : Prop := p = q ∨ p = rot q ∨ p = rot (rot q) ∨ p = rot (rot (rot q))
def canon (p : P) : ℕ × ℕ := (min p.1.natAbs p.2.natAbs, max p.1.natAbs p.2.natAbs)

lemma lines13 (a b : ℤ) (h : (a ^ 2 + b ^ 2) % 13 = 0) : (3 * a + 2 * b) % 13 = 0 ∨ (3 * b + 2 * a) % 13 = 0 := by
  have h' : ((a % 13) ^ 2 + (b % 13) ^ 2) % 13 = 0 := by rw [Int.add_emod] at h ⊢; simp only [pow_two, ← Int.mul_emod] at *; exact h
  have := Int.emod_nonneg a (by decide : (13 : ℤ) ≠ 0); have := Int.emod_nonneg b (by decide : (13 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos a (by decide : (0 : ℤ) < 13); have := Int.emod_lt_of_pos b (by decide : (0 : ℤ) < 13)
  generalize hx : a % 13 = x at *; generalize hy : b % 13 = y at *
  interval_cases x <;> interval_cases y <;> norm_num at h' <;> omega

lemma descend (k : ℕ) (p : P) (hn : p.1 ^ 2 + p.2 ^ 2 = 2 * 13 ^ k) (hp : p.1 % 13 ≠ 0 ∨ p.2 % 13 ≠ 0)
    (ho : k = 0 ∨ (3 * p.1 + 2 * p.2) % 13 = 0) : Orb p (z k) := by
  induction k generalizing p with
  | zero =>
    obtain ⟨a, b⟩ := p; change a ^ 2 + b ^ 2 = 2 * 13 ^ 0 at hn
    have : -1 ≤ a := (by nlinarith [sq_nonneg b]); have : a ≤ 1 := by nlinarith [sq_nonneg b]
    have : -1 ≤ b := (by nlinarith [sq_nonneg a]); have : b ≤ 1 := by nlinarith [sq_nonneg a]
    interval_cases a <;> interval_cases b <;> norm_num [Orb, z, rot] at *
  | succ k ih =>
    obtain ⟨a, b⟩ := p; rcases ho with ho | ho; · omega
    change (3 * a + 2 * b) % 13 = 0 at ho
    set u := (3 * a + 2 * b) / 13; set v := (3 * b - 2 * a) / 13
    have hu : 13 * u = 3 * a + 2 * b := by omega
    have hv : 13 * v = 3 * b - 2 * a := by omega
    have ha : 3 * u - 2 * v = a := by linarith
    have hb : 2 * u + 3 * v = b := by linarith
    have hn' : u ^ 2 + v ^ 2 = 2 * 13 ^ k := by change a ^ 2 + b ^ 2 = 2 * 13 ^ (k + 1) at hn; rw [← ha, ← hb, pow_succ 13 k] at hn; linarith only [hn]
    have ho' : k = 0 ∨ (3 * u + 2 * v) % 13 = 0 := by
      cases k with
      | zero => exact Or.inl rfl
      | succ j =>
        right; rcases lines13 u v (by rw [hn', pow_succ]; omega) with h | h
        · exact h
        · exfalso; omega
    have hmo := ih (u, v) hn' (by change a % 13 ≠ 0 ∨ b % 13 ≠ 0 at hp; omega) ho'
    rw [← (Prod.ext ha hb : mul (u, v) = (a, b))]
    rcases hmo with h | h | h | h <;> rw [h]
    · exact Or.inl rfl
    · right; left; ext <;> simp [mul, rot, z] <;> ring
    · right; right; left; ext <;> simp [mul, rot, z] <;> ring
    · right; right; right; ext <;> simp [mul, rot, z] <;> ring

lemma canon_orb {p q : P} (h : Orb p q) : canon p = canon q := by
  have cr (x : P) : canon (rot x) = canon x := by simp [canon, rot, min_comm, max_comm]
  rcases h with h | h | h | h <;> simp [h, cr]

def C (s : ℕ) : Set (ℕ × ℕ) := {p | p.1 % 6 = 5 ∧ p.2 % 6 = 5 ∧ p.1 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 2 * 169 ^ s}
def sc (p : ℕ × ℕ) : ℕ × ℕ := (13 * p.1, 13 * p.2)
lemma injSc : Function.Injective sc := fun ⟨_, _⟩ ⟨_, _⟩ h => by simpa [sc] using h

lemma finC (s : ℕ) : (C s).Finite :=
  ((Set.finite_Iic (2 * 169 ^ s)).prod (Set.finite_Iic (2 * 169 ^ s))).subset fun ⟨a, b⟩ ⟨_, _, _, hn⟩ => by
    change a ^ 2 + b ^ 2 = 2 * 169 ^ s at hn; change a ≤ _ ∧ b ≤ _
    exact ⟨by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) a], by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) b]⟩

lemma scaleC (s : ℕ) : sc '' C s ⊆ C (s + 1) := by
  rintro _ ⟨⟨a, b⟩, ⟨ha, hb, hl, hn⟩, rfl⟩
  change a % 6 = 5 at ha; change b % 6 = 5 at hb; change a < b at hl; change a ^ 2 + b ^ 2 = 2 * 169 ^ s at hn
  exact ⟨by change (13 * a) % 6 = 5; omega, by change (13 * b) % 6 = 5; omega, by change 13 * a < 13 * b; omega,
    by change (13 * a) ^ 2 + (13 * b) ^ 2 = 2 * 169 ^ (s + 1); rw [pow_succ 169]; linarith only [hn]⟩

lemma normPow (s : ℕ) : (13 : ℤ) ^ (2 * s) = 169 ^ s := by rw [pow_mul]; norm_num

def w (j : ℕ) := z (4 * j + 2)
lemma wNext (j : ℕ) : w (j + 1) = (-119 * (w j).1 - 120 * (w j).2, 120 * (w j).1 - 119 * (w j).2) := by
  unfold w; rw [show 4 * (j + 1) + 2 = 4 * j + 2 + 4 by omega]; ext <;> simp [z, mul] <;> ring

lemma wMod (j : ℕ) : (w j).1 % 6 = 5 ∧ (w j).2 % 6 = 5 := by
  induction j with
  | zero => decide
  | succ j ih => rw [wNext]; change (-119 * (w j).1 - 120 * (w j).2) % 6 = 5 ∧ (120 * (w j).1 - 119 * (w j).2) % 6 = 5; constructor <;> omega

lemma allCounts (n : ℕ) : ∃ s, (C s).ncard = n := by
  have cMono : Monotone fun s => (C s).ncard := monotone_nat_of_le_succ fun s => by
    simpa [Set.ncard_image_of_injective _ injSc] using Set.ncard_le_ncard (scaleC s) (finC _)
  have cStep (s : ℕ) : (C (s + 1)).ncard ≤ (C s).ncard + 1 := by
    have hcov : C (s + 1) ⊆ insert (canon (z (2 * (s + 1)))) (sc '' C s) := by
      rintro ⟨a, b⟩ ⟨ha, hb, hl, hn⟩
      change a % 6 = 5 at ha; change b % 6 = 5 at hb; change a < b at hl; change a ^ 2 + b ^ 2 = 2 * 169 ^ (s + 1) at hn
      by_cases h : a % 13 = 0 ∧ b % 13 = 0
      · right; obtain ⟨u, rfl⟩ := Nat.dvd_of_mod_eq_zero h.1; obtain ⟨v, rfl⟩ := Nat.dvd_of_mod_eq_zero h.2
        exact ⟨(u, v), ⟨by change u % 6 = 5; omega, by change v % 6 = 5; omega, by change u < v; omega,
          by change u ^ 2 + v ^ 2 = 2 * 169 ^ s; rw [pow_succ 169] at hn; linarith only [hn]⟩, rfl⟩
      · left; have hh : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = 2 * 13 ^ (2 * s + 1 + 1) := by
          have : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = 2 * (169 : ℤ) ^ (s + 1) := by exact_mod_cast hn
          rw [← normPow] at this; convert this using 1; ring_nf
        have hp : (a : ℤ) % 13 ≠ 0 ∨ (b : ℤ) % 13 ≠ 0 := by omega
        have he : canon ((a : ℤ), (b : ℤ)) = canon (z (2 * s + 1 + 1)) := by
          rcases lines13 (a : ℤ) (b : ℤ) (by rw [hh, pow_succ]; omega) with h1 | h1
          · exact canon_orb (descend _ _ hh hp (Or.inr h1))
          · rw [show canon ((a : ℤ), (b : ℤ)) = canon ((b : ℤ), (a : ℤ)) by simp [canon, min_comm, max_comm]]
            exact canon_orb (descend _ ((b : ℤ), (a : ℤ)) (by simpa [add_comm] using hh) hp.symm (Or.inr h1))
        simpa [canon, Nat.min_eq_left hl.le, Nat.max_eq_right hl.le, Nat.mul_add] using he
    exact (Set.ncard_le_ncard hcov (((finC s).image sc).insert _)).trans
      ((Set.ncard_insert_le _ _).trans_eq (by rw [Set.ncard_image_of_injective _ injSc]))
  have zN (k : ℕ) : (z k).1 ^ 2 + (z k).2 ^ 2 = 2 * 13 ^ k := by
    induction k with | zero => decide | succ k ih => simp only [z, mul, pow_succ (13 : ℤ)]; linarith only [ih]
  have zP (k : ℕ) : (2 * (z k).1 + 3 * (z k).2) % 13 ≠ 0 := by
    induction k with | zero => decide | succ k ih => simp only [z, mul]; omega
  have hu (m : ℕ) : ∃ s, m ≤ (C s).ncard := by
    induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨s, hs⟩ := ih
      have ⟨j, hj, ha, hb⟩ : ∃ i ≥ s, 0 < (w i).1 ∧ 0 < (w i).2 := by
        by_contra! h
        have hm := (wMod s).1
        have h0 := h s le_rfl; have h1 := h (s + 1) (by omega); have h2 := h (s + 2) (by omega); have h3 := h (s + 3) (by omega)
        have h4 := h (s + 4) (by omega); have h5 := h (s + 5) (by omega); have h6 := h (s + 6) (by omega); have h7 := h (s + 7) (by omega)
        simp only [Nat.add_succ, Nat.add_zero, wNext] at h1 h2 h3 h4 h5 h6 h7
        have hx : (w s).1 < 0 ∨ 0 < (w s).1 := by omega
        clear hm; rcases hx with hx | hx <;> omega
      have hinc : (C (2 * j)).ncard < (C (2 * j + 1)).ncard := by
        set a := (w j).1.natAbs; set b := (w j).2.natAbs
        have ea : (a : ℤ) = (w j).1 := (by omega); have eb : (b : ℤ) = (w j).2 := by omega
        have hn := zN (4 * j + 2); have hp := zP (4 * j + 2)
        change (w j).1 ^ 2 + (w j).2 ^ 2 = 2 * 13 ^ (4 * j + 2) at hn
        change (2 * (w j).1 + 3 * (w j).2) % 13 ≠ 0 at hp
        rw [show 4 * j + 2 = 2 * (2 * j + 1) by omega, normPow, ← ea, ← eb] at hn
        have he : a ^ 2 + b ^ 2 = 2 * 169 ^ (2 * j + 1) := by exact_mod_cast hn
        have hne : a ≠ b := fun hab => by rcases lines13 _ _ (by rw [hn, pow_succ 169]; omega) with h | h <;> omega
        have hm := wMod j; have hma : a % 6 = 5 := (by omega); have hmb : b % 6 = 5 := by omega
        have hc : (min a b, max a b) ∈ C (2 * j + 1) := by
          rcases lt_or_gt_of_ne hne with h | h
          · simpa only [min_eq_left h.le, max_eq_right h.le] using (show (a, b) ∈ C (2 * j + 1) from ⟨hma, hmb, h, he⟩)
          · simpa only [min_eq_right h.le, max_eq_left h.le] using (show (b, a) ∈ C (2 * j + 1) from ⟨hmb, hma, h, by simpa [add_comm] using he⟩)
        have hf : (min a b, max a b) ∉ sc '' C (2 * j) := fun ⟨⟨u, v⟩, _, hu⟩ => by
          change (13 * u, 13 * v) = (min a b, max a b) at hu; rcases le_total a b with h | h <;> simp [h] at hu <;> omega
        have hnc := Set.ncard_le_ncard (Set.insert_subset hc (scaleC (2 * j))) (finC _)
        rw [Set.ncard_insert_of_notMem hf ((finC _).image _), Set.ncard_image_of_injective _ injSc] at hnc; omega
      have hmo := cMono (show s ≤ 2 * j by omega); exact ⟨2 * j + 1, by dsimp at hmo; omega⟩
  have h0 : C 0 = ∅ := Set.eq_empty_iff_forall_notMem.2 fun ⟨a, b⟩ ⟨ha, _, _, hn⟩ => by
    change a % 6 = 5 at ha; change a ^ 2 + b ^ 2 = 2 * 169 ^ 0 at hn; have : 5 ≤ a := (by omega); nlinarith
  classical
  obtain ⟨s, hs⟩ := hu n
  induction s with
  | zero => exact ⟨0, by simp [h0] at hs ⊢; omega⟩
  | succ s ih =>
    by_cases h : n ≤ (C s).ncard
    · exact ih h
    · exact ⟨s + 1, by have := cStep s; omega⟩

lemma valEq (a : ℕ) (ha : a % 6 = 5) : a ^ 2 = 24 * (a ^ 2 / 24) + 1 := by
  have : a ^ 2 % 24 = 1 := by
    rcases (show a = 12 * (a / 12) + 5 ∨ a = 12 * (a / 12) + 11 by omega) with h | h <;> (conv_lhs => rw [h]); all_goals (ring_nf; omega)
  omega

lemma reprCount (s : ℕ) : (C s).ncard = (representations (169 ^ s / 12)).ncard := by
  have hfam : 2 * 169 ^ s = 24 * (169 ^ s / 12) + 2 := by
    have h12 : 169 ^ s % 12 = 1 := by induction s with | zero => decide | succ t ih => rw [pow_succ]; omega
    omega
  have hpent (a : ℕ) (ha : a % 6 = 5) : IsPentagonal (a ^ 2 / 24) := by
    refine ⟨a / 6 + 1, by omega, ?_⟩
    have h := valEq a ha; rw [show 3 * (a / 6 + 1) - 1 = 3 * (a / 6) + 2 by omega]
    conv_lhs at h => rw [show a = 6 * (a / 6) + 5 by omega]
    nlinarith only [h]
  apply Set.ncard_congr (fun p _ => (p.1 ^ 2 / 24, p.2 ^ 2 / 24))
  · rintro ⟨a, b⟩ ⟨ha, hb, hl, hn⟩
    change a % 6 = 5 at ha; change b % 6 = 5 at hb; change a < b at hl; change a ^ 2 + b ^ 2 = 2 * 169 ^ s at hn
    have ea := valEq a ha; have eb := valEq b hb; have : 5 ≤ a := by omega
    exact ⟨by change 0 < a ^ 2 / 24; nlinarith, by change a ^ 2 / 24 < b ^ 2 / 24; nlinarith, hpent a ha, hpent b hb,
      by change a ^ 2 / 24 + b ^ 2 / 24 = _; omega⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ ⟨ha, hb, _, _⟩ ⟨hc, hd, _, _⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have ea := valEq a ha; have eb := valEq b hb; have ec := valEq c hc; have ed := valEq d hd
    rw [h1] at ea; rw [h2] at eb; exact Prod.ext (by dsimp; nlinarith) (by dsimp; nlinarith)
  · rintro ⟨m, n⟩ ⟨_, hl, ⟨k1, hk1, he1⟩, ⟨k2, hk2, he2⟩, hs⟩
    obtain ⟨j1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k1 ≠ 0)
    obtain ⟨j2, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k2 ≠ 0)
    set a := 6 * j1 + 5; set b := 6 * j2 + 5
    rw [show 3 * (j1 + 1) - 1 = 3 * j1 + 2 by omega] at he1; rw [show 3 * (j2 + 1) - 1 = 3 * j2 + 2 by omega] at he2
    have ea : (6 * j1 + 5) ^ 2 = 24 * m + 1 := by nlinarith only [he1]
    have eb : (6 * j2 + 5) ^ 2 = 24 * n + 1 := by nlinarith only [he2]
    have ev := valEq (6 * j1 + 5) (by omega); have ew := valEq (6 * j2 + 5) (by omega)
    change m < n at hl; change m + n = _ at hs
    exact ⟨(6 * j1 + 5, 6 * j2 + 5), ⟨by omega, by omega, by change 6 * j1 + 5 < 6 * j2 + 5; nlinarith, by change (6 * j1 + 5) ^ 2 + (6 * j2 + 5) ^ 2 = _; omega⟩,
      Prod.ext (by dsimp; omega) (by dsimp; omega)⟩

end OMA.P_a332989

theorem OMA.solution : type_of% @OMA.S_oeis_a332989.main := fun n _ =>
  let ⟨s, h⟩ := OMA.P_a332989.allCounts n; ⟨_, (OMA.P_a332989.reprCount s).symm.trans h⟩

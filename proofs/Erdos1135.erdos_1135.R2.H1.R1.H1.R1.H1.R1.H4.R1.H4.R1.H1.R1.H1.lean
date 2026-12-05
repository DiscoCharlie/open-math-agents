import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1

open Function

private def cT (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private def affStep (ab : ℕ × ℕ) : ℕ × ℕ :=
  if ab.2 % 2 = 0 then (ab.1 / 2, ab.2 / 2) else ((3 * ab.1) / 2, (3 * ab.2 + 1) / 2)

private lemma cT_affStep (a b q : ℕ) (ha : 2 ∣ a) :
    cT (a * q + b) = (affStep (a, b)).1 * q + (affStep (a, b)).2 := by
  rcases ha with ⟨a', rfl⟩
  dsimp only [cT, affStep]
  rw [mul_assoc]
  set x := a' * q
  have h1 : 2 * a' / 2 = a' := by omega
  have h2 : 3 * (2 * a') / 2 = 3 * a' := by omega
  by_cases hb : b % 2 = 0
  · have hmod : (2 * x + b) % 2 = 0 := by omega
    rw [if_pos hmod, if_pos hb, h1]
    dsimp only [x]
    omega
  · have hmod : (2 * x + b) % 2 ≠ 0 := by omega
    rw [if_neg hmod, if_neg hb, h2]
    have h3 : 3 * a' * q = 3 * x := by dsimp only [x]; ring
    rw [h3]
    omega

private def affIter : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, ab => ab
  | k + 1, ab => affIter k (affStep ab)

private lemma cT_affIter : ∀ (k a b q : ℕ), 2 ^ k ∣ a →
    cT^[k] (a * q + b) = (affIter k (a, b)).1 * q + (affIter k (a, b)).2
  | 0, a, b, q, _ => rfl
  | k + 1, a, b, q, ha => by
    rw [Function.iterate_succ_apply]
    have h2 : 2 ∣ a := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero k)) ha
    rw [cT_affStep a b q h2]
    have hpow : 2 ^ k ∣ (affStep (a, b)).1 := by
      rcases ha with ⟨m, rfl⟩
      dsimp only [affStep]
      split_ifs
      · refine ⟨m, ?_⟩
        rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
      · refine ⟨3 * m, ?_⟩
        rw [pow_succ', mul_assoc]
        have : 3 * (2 * (2 ^ k * m)) = 2 * (2 ^ k * (3 * m)) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    exact cT_affIter k (affStep (a, b)).1 (affStep (a, b)).2 q hpow

private def dropsIn (r : ℕ) : Bool :=
  let ab := affIter 18 (262144, r)
  let qmin := if 2048 < r then 0 else 1
  decide (ab.1 < 262144 ∧ ab.1 * qmin + ab.2 < 262144 * qmin + r)

private lemma dropsIn_sound (r : ℕ) (h : dropsIn r = true) :
    ∀ n : ℕ, 2048 < n → n % 262144 = r → ∃ k : ℕ, cT^[k] n < n := by
  intro n hn hmod
  refine ⟨18, ?_⟩
  have hdiv : 262144 * (n / 262144) + r = n := by
    rw [← hmod]; exact Nat.div_add_mod n 262144
  have hpow : 2 ^ 18 ∣ 262144 := by decide
  have hiter := cT_affIter 18 262144 r (n / 262144) hpow
  rw [hdiv] at hiter
  rw [hiter]
  dsimp only [dropsIn] at h
  rw [decide_eq_true_eq] at h
  rcases h with ⟨ha, hbase⟩
  by_cases hr : 2048 < r
  · simp only [hr, ↓reduceIte, mul_zero, zero_add] at hbase
    have hmul : (affIter 18 (262144, r)).1 * (n / 262144) ≤ 262144 * (n / 262144) :=
      Nat.mul_le_mul_right _ (le_of_lt ha)
    omega
  · simp only [hr, ↓reduceIte, mul_one] at hbase
    have hq1 : 1 ≤ n / 262144 := by omega
    have hmul : (affIter 18 (262144, r)).1 * (n / 262144 - 1) ≤ 262144 * (n / 262144 - 1) :=
      Nat.mul_le_mul_right _ (le_of_lt ha)
    have h1 : (affIter 18 (262144, r)).1 * (n / 262144) =
        (affIter 18 (262144, r)).1 + (affIter 18 (262144, r)).1 * (n / 262144 - 1) := by
      cases hq : n / 262144 with
      | zero => omega
      | succ m => simp [Nat.mul_succ]; omega
    have h2 : 262144 * (n / 262144) = 262144 + 262144 * (n / 262144 - 1) := by
      cases hq : n / 262144 with
      | zero => omega
      | succ m => simp [Nat.mul_succ]; omega
    omega

theorem OMA.solution :
    OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1]
  have hall : ([2043, 2811, 6139, 7419, 8955, 14331, 15355, 23547, 66299, 157947, 162555, 200955, 203003, 207099, 207611, 211707, 212219, 215291, 219131, 219899, 220923, 228347, 229115] : List ℕ).all dropsIn = true := by decide
  intro n hn hmem
  have hd : dropsIn (n % 262144) = true := List.all_eq_true.mp hall (n % 262144) hmem
  exact dropsIn_sound (n % 262144) hd n hn rfl

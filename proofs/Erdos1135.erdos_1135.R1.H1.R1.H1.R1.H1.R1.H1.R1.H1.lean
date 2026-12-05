import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H1_R1

open CollatzConjecture Function

private def tStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 < 1048576 ∨ p.1 % 2 = 1 then p
  else if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2)
  else (3 * p.1 / 2, (3 * p.2 + 1) / 2)

private lemma tStep_sound (p : ℕ × ℕ) (q : ℕ) :
    ∃ k : ℕ, collatzStep^[k] (p.1 * q + p.2) = (tStep p).1 * q + (tStep p).2 := by
  dsimp only [tStep]
  split_ifs with h1 h2
  · exact ⟨0, rfl⟩
  · refine ⟨1, ?_⟩
    obtain ⟨a, ha⟩ : ∃ a, p.1 = 2 * a := ⟨p.1 / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, p.2 = 2 * b := ⟨p.2 / 2, by omega⟩
    have hev : Even (p.1 * q + p.2) := ⟨a * q + b, by rw [ha, hb]; ring⟩
    simp only [Function.iterate_one, collatzStep, hev, ↓reduceIte]
    rw [ha, hb]
    have h1 : 2 * a * q + 2 * b = 2 * (a * q + b) := by ring
    rw [h1, Nat.mul_div_cancel_left _ (by norm_num),
      Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
  · refine ⟨2, ?_⟩
    obtain ⟨a, ha⟩ : ∃ a, p.1 = 2 * a := ⟨p.1 / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, p.2 = 2 * b + 1 := ⟨p.2 / 2, by omega⟩
    have hodd : ¬ Even (p.1 * q + p.2) := by
      rw [Nat.even_iff, ha, hb]; omega
    have hev2 : Even (3 * (p.1 * q + p.2) + 1) := ⟨3 * a * q + 3 * b + 2, by rw [ha, hb]; ring⟩
    simp only [Function.iterate_succ_apply', Function.iterate_one, collatzStep, hodd, hev2, ↓reduceIte]
    rw [ha, hb]
    have h1 : 3 * (2 * a * q + (2 * b + 1)) + 1 = 2 * (3 * a * q + (3 * b + 2)) := by ring
    have h2 : 3 * (2 * a) = 2 * (3 * a) := by ring
    have h3 : 3 * (2 * b + 1) + 1 = 2 * (3 * b + 2) := by ring
    rw [h1, h2, h3, Nat.mul_div_cancel_left _ (by norm_num),
      Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]

private lemma tStep_iter_sound (p : ℕ × ℕ) (q : ℕ) :
    ∀ m : ℕ, ∃ k : ℕ, collatzStep^[k] (p.1 * q + p.2) = (tStep^[m] p).1 * q + (tStep^[m] p).2
  | 0 => ⟨0, rfl⟩
  | m + 1 => by
    rcases tStep_iter_sound p q m with ⟨k1, hk1⟩
    rcases tStep_sound (tStep^[m] p) q with ⟨k2, hk2⟩
    refine ⟨k2 + k1, ?_⟩
    rw [Function.iterate_add_apply, hk1, hk2, Function.iterate_succ_apply']

theorem OMA.solution :
    OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n _hn
  dsimp only
  rintro ⟨h1, h2⟩
  rcases tStep_iter_sound (1048576, n % 1048576) (n / 1048576) 20 with ⟨k, hk⟩
  have hdecomp : 1048576 * (n / 1048576) + n % 1048576 = n := Nat.div_add_mod n 1048576
  rw [hdecomp] at hk
  refine ⟨k, ?_⟩
  rw [hk]
  change (tStep^[20] (1048576, n % 1048576)).1 < 1048576 at h1
  change (tStep^[20] (1048576, n % 1048576)).2 < n % 1048576 at h2
  have hmul : (tStep^[20] (1048576, n % 1048576)).1 * (n / 1048576) ≤ 1048576 * (n / 1048576) :=
    Nat.mul_le_mul_right _ (le_of_lt h1)
  omega

import OMAStatements.S_oeis_a307616
import Mathlib

open OMA.S_oeis_a307616 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a307616.main) := by
  classical
  have dvd_or {n k a b : ℕ} (hv : validA307616 n k) (ha : 2 ≤ a) (hb : 2 ≤ b)
      (hc : Nat.Coprime a b) (hle : a * b ≤ n) : a ∣ k ∨ b ∣ k := by
    by_contra h; push Not at h
    have hpp := hv.2 (a * b) (by nlinarith) hle
    obtain ⟨qa, hqa⟩ := Nat.gcd_dvd_left a k; obtain ⟨qb, hqb⟩ := Nat.gcd_dvd_left b k
    have hga : 0 < Nat.gcd a k := Nat.gcd_pos_of_pos_left k (by omega)
    have hgb : 0 < Nat.gcd b k := Nat.gcd_pos_of_pos_left k (by omega)
    have hqa2 : 2 ≤ qa := by
      rcases lt_or_ge qa 2 with hlt | hge
      · interval_cases qa
        · simp at hqa; omega
        · rw [mul_one] at hqa; exact absurd (hqa ▸ Nat.gcd_dvd_right a k) h.1
      · exact hge
    have hqb2 : 2 ≤ qb := by
      rcases lt_or_ge qb 2 with hlt | hge
      · interval_cases qb
        · simp at hqb; omega
        · rw [mul_one] at hqb; exact absurd (hqb ▸ Nat.gcd_dvd_right b k) h.2
      · exact hge
    have hprod : a * b / Nat.gcd (a * b) k = qa * qb := by
      rw [Nat.gcd_comm (a * b) k, hc.gcd_mul k, Nat.gcd_comm k a, Nat.gcd_comm k b]
      exact Nat.div_eq_of_eq_mul_right (Nat.mul_pos hga hgb) (by nth_rw 1 [hqa, hqb]; ring)
    have hcq : Nat.Coprime qa qb :=
      (hc.coprime_dvd_left ⟨Nat.gcd a k, by linarith⟩).coprime_dvd_right ⟨Nat.gcd b k, by linarith⟩
    rw [hprod] at hpp
    rcases hpp with h1 | hpp
    · nlinarith
    · rw [isPrimePow_nat_iff] at hpp; rcases hpp with ⟨p, e, hp, _, hpe⟩
      have pdvd {x y : ℕ} (hx : 2 ≤ x) (hxy : x * y = p ^ e) : p ∣ x := by
        obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp ⟨y, hxy.symm⟩
        cases r with | zero => simp at hr; omega | succ r => rw [hr]; exact dvd_pow_self p (by omega)
      exact hp.not_dvd_one (hcq.gcd_eq_one ▸ Nat.dvd_gcd (pdvd hqa2 hpe.symm) (pdvd hqb2 (by rw [mul_comm, ← hpe])))
  have hle_of_dvd {k d m : ℕ} (hk : 1 ≤ k) (hd : d ∣ k) (hm : m ≤ d) : m ≤ k :=
    hm.trans (Nat.le_of_dvd (by omega) hd)
  have hstruct {k : ℕ} (hv : validA307616 76 k) : (8 ∣ k ∧ 3 ∣ k ∧ 5 ∣ k ∧ (9 ∣ k ∨ 7 ∣ k)) ∨ 1260 ≤ k := by
    by_cases h4 : 4 ∣ k
    · by_cases h3 : 3 ∣ k
      · by_cases h5 : 5 ∣ k
        · by_cases h8 : 8 ∣ k
          · exact Or.inl ⟨h8, h3, h5, dvd_or hv (by omega) (by omega) (by decide) (by omega)⟩
          · have h7 := (dvd_or hv (a := 8) (b := 7) (by omega) (by omega) (by decide) (by omega)).resolve_left h8
            have h9 := (dvd_or hv (a := 8) (b := 9) (by omega) (by omega) (by decide) (by omega)).resolve_left h8
            exact Or.inr (hle_of_dvd hv.1 (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd h4 h9) h5) h7) (by decide))
        · have h8 := (dvd_or hv (a := 5) (b := 8) (by omega) (by omega) (by decide) (by omega)).resolve_left h5
          have h9 := (dvd_or hv (a := 5) (b := 9) (by omega) (by omega) (by decide) (by omega)).resolve_left h5
          have h7 := (dvd_or hv (a := 5) (b := 7) (by omega) (by omega) (by decide) (by omega)).resolve_left h5
          have h11 := (dvd_or hv (a := 5) (b := 11) (by omega) (by omega) (by decide) (by omega)).resolve_left h5
          exact Or.inr (hle_of_dvd hv.1 (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd h8 h9) h7) h11) (by decide))
      · have h11 := (dvd_or hv (a := 3) (b := 11) (by omega) (by omega) (by decide) (by omega)).resolve_left h3
        have h13 := (dvd_or hv (a := 3) (b := 13) (by omega) (by omega) (by decide) (by omega)).resolve_left h3
        have h17 := (dvd_or hv (a := 3) (b := 17) (by omega) (by omega) (by decide) (by omega)).resolve_left h3
        exact Or.inr (hle_of_dvd hv.1 (Nat.lcm_dvd (Nat.lcm_dvd h11 h13) h17) (by decide))
    · have h11 := (dvd_or hv (a := 4) (b := 11) (by omega) (by omega) (by decide) (by omega)).resolve_left h4
      have h13 := (dvd_or hv (a := 4) (b := 13) (by omega) (by omega) (by decide) (by omega)).resolve_left h4
      have h17 := (dvd_or hv (a := 4) (b := 17) (by omega) (by omega) (by decide) (by omega)).resolve_left h4
      exact Or.inr (hle_of_dvd hv.1 (Nat.lcm_dvd (Nat.lcm_dvd h11 h13) h17) (by decide))
  have hpp_chk {x : ℕ} (h : x = 1 ∨ ∃ p ∈ List.range 74, ∃ e ∈ List.range 7, p.Prime ∧ 1 ≤ e ∧ p ^ e = x) :
      isPrimePowerOrOne x := by
    rcases h with rfl | ⟨p, _, e, _, hp, he, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨p, e, hp.prime, by omega, rfl⟩
  have h76 : a307616 76 = 360 := by
    unfold a307616
    refine le_antisymm
      (Nat.find_min' _ ⟨by omega, fun i h1 h2 => hpp_chk ((by decide +kernel :
        ∀ j : Fin 77, 1 ≤ j.1 → let x := j.1 / Nat.gcd j.1 360
        x = 1 ∨ ∃ p ∈ List.range 74, ∃ e ∈ List.range 7, p.Prime ∧ 1 ≤ e ∧ p ^ e = x) ⟨i, by omega⟩ h1)⟩)
      ((fun {k} (hv : validA307616 76 k) => (by
        rcases hstruct hv with ⟨h8, h3, h5, h9 | h7⟩ | hge
        · exact hle_of_dvd hv.1 (Nat.lcm_dvd (Nat.lcm_dvd h8 h9) h5) (by decide)
        · exact hle_of_dvd hv.1 (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd h8 h3) h5) h7) (by decide)
        · omega : 360 ≤ k)) (Nat.find_spec _))
  have h77 : a307616 77 = 840 := by
    unfold a307616
    refine le_antisymm
      (Nat.find_min' _ ⟨by omega, fun i h1 h2 => hpp_chk ((by decide +kernel :
        ∀ j : Fin 78, 1 ≤ j.1 → let x := j.1 / Nat.gcd j.1 840
        x = 1 ∨ ∃ p ∈ List.range 74, ∃ e ∈ List.range 7, p.Prime ∧ 1 ≤ e ∧ p ^ e = x) ⟨i, by omega⟩ h1)⟩)
      ((fun {k} (hv : validA307616 77 k) => (by
        rcases hstruct ⟨hv.1, fun i h1 h2 => hv.2 i h1 (by omega)⟩ with ⟨h8, h3, h5, _⟩ | hge
        · rcases dvd_or hv (a := 7) (b := 11) (by omega) (by omega) (by decide) (by omega) with h7 | h11
          · exact hle_of_dvd hv.1 (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd h8 h3) h5) h7) (by decide)
          · exact hle_of_dvd hv.1 (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd h8 h3) h5) h11) (by decide)
        · omega : 840 ≤ k)) (Nat.find_spec _))
  intro h
  have := h 77 (by omega)
  rw [show (77 - 1 : ℕ) = 76 by rfl, h76, h77] at this
  have : 360 ∣ 840 := ⟨_, this⟩
  omega

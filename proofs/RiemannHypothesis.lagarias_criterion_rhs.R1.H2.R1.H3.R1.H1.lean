import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H3_R1

open Real Finset
open scoped ArithmeticFunction.sigma

private lemma prime_dvd_of_CA {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    {e : ℝ} (he0 : 0 < e) (he28 : e ≤ (1 : ℝ) / 28)
    (hCA : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e)
    (hpow : (p : ℝ) ^ 29 < ((p : ℝ) + 1) ^ 28) : p ∣ m := by
  by_contra hndvd
  have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hndvd
  have hsig_mul : σ 1 (p * m) = σ 1 p * σ 1 m :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have hsig_p : σ 1 p = p + 1 := by
    rw [ArithmeticFunction.sigma_one_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm]
    omega
  have hkm : 0 < p * m := Nat.mul_pos hp.pos hm
  have hle := hCA (p * m) hkm
  rw [hsig_mul, hsig_p] at hle
  have hsig_m_pos : (0 : ℝ) < (σ 1 m : ℝ) := by
    have h1 : 1 ≤ σ 1 m := by
      rw [ArithmeticFunction.sigma_one_apply]
      calc 1 ≤ ∑ d ∈ ({1} : Finset ℕ), d := by simp
        _ ≤ ∑ d ∈ m.divisors, d := Finset.sum_le_sum_of_subset
            (Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨one_dvd m, hm.ne'⟩))
    exact_mod_cast h1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hme_pos : (0 : ℝ) < (m : ℝ) ^ e := Real.rpow_pos_of_pos hm_pos e
  have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := Real.rpow_pos_of_pos hp_pos e
  have hrhs_pos : (0 : ℝ) < (σ 1 m : ℝ) / m / (m : ℝ) ^ e := by positivity
  have hfac : ((p + 1) * σ 1 m : ℕ) / ((p * m : ℕ) : ℝ) / ((p * m : ℕ) : ℝ) ^ e =
      (((p : ℝ) + 1) / (p : ℝ) / (p : ℝ) ^ e) * ((σ 1 m : ℝ) / m / (m : ℝ) ^ e) := by
    push_cast
    rw [Real.mul_rpow hp_pos.le hm_pos.le]
    ring
  rw [hfac] at hle
  have hrat_le : ((p : ℝ) + 1) / (p : ℝ) / (p : ℝ) ^ e ≤ 1 := by
    have := (mul_le_iff_le_one_left hrhs_pos).mp hle
    exact this
  have hpe_ge : ((p : ℝ) + 1) / (p : ℝ) ≤ (p : ℝ) ^ e := by
    rwa [div_le_one hpe_pos] at hrat_le
  have hpe_le28 : (p : ℝ) ^ e ≤ (p : ℝ) ^ ((1 : ℝ) / 28) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) he28
  have hcmp : ((p : ℝ) + 1) / (p : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 28) := le_trans hpe_ge hpe_le28
  have hpow28 : (((p : ℝ) + 1) / (p : ℝ)) ^ (28 : ℕ) ≤ ((p : ℝ) ^ ((1 : ℝ) / 28)) ^ (28 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hcmp 28
  have hrhs28 : ((p : ℝ) ^ ((1 : ℝ) / 28)) ^ (28 : ℕ) = (p : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    norm_num
  rw [hrhs28, div_pow, div_le_iff₀ (by positivity)] at hpow28
  have hpow29 : (p : ℝ) * (p : ℝ) ^ 28 = (p : ℝ) ^ 29 := by ring
  linarith

theorem OMA.solution :
    OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1_H3_R1.H1 := by
  intro m hm ⟨e, he0, he28, hCA⟩
  have h2 : 2 ∣ m := prime_dvd_of_CA hm Nat.prime_two he0 he28 hCA (by norm_num)
  have h3 : 3 ∣ m := prime_dvd_of_CA hm Nat.prime_three he0 he28 hCA (by norm_num)
  have h5 : 5 ∣ m := prime_dvd_of_CA hm (by decide) he0 he28 hCA (by norm_num)
  have h7 : 7 ∣ m := prime_dvd_of_CA hm (by decide) he0 he28 hCA (by norm_num)
  have h11 : 11 ∣ m := prime_dvd_of_CA hm (by decide) he0 he28 hCA (by norm_num)
  have h2310 : 2310 ∣ m := by
    have h6 : 6 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 h3
    have h30 : 30 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h6 h5
    have h210 : 210 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h30 h7
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h210 h11
  refine ⟨h2310, ?_⟩
  have hsub : ({2, 3, 5, 7, 11} : Finset ℕ) ⊆ m.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rw [Nat.mem_primeFactors]
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, h2, hm.ne'⟩
    · exact ⟨by decide, h3, hm.ne'⟩
    · exact ⟨by decide, h5, hm.ne'⟩
    · exact ⟨by decide, h7, hm.ne'⟩
    · exact ⟨by decide, h11, hm.ne'⟩
  have hcard5 : ({2, 3, 5, 7, 11} : Finset ℕ).card = 5 := by decide
  calc 5 = ({2, 3, 5, 7, 11} : Finset ℕ).card := hcard5.symm
    _ ≤ m.primeFactors.card := Finset.card_le_card hsub

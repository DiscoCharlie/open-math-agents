import OMAReductions.R_Erdos3_erdos_3_variants_green_tao_R2_H2_R1

namespace OMA.R_Erdos3_erdos_3_variants_green_tao_R2_H2_R1_H2_R1

def H1 : Prop :=
  (∀ κ : ℝ, 0 < κ → ∃ m : ℕ, (1 : ℝ) / (2 : ℝ) ^ m ≤ κ) ∧
  (∀ K : ℕ, ∃ r : ℕ, K ≤ 2 ^ r) ∧
  (∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N →
    (S.card : ℝ) / N ≤ 1 ∧
    (∀ c C : ℝ, 0 < C → S.card = 0 → (S.card : ℝ) ≤ C * ((N : ℝ) * Real.log N ^ (-c))))

def H2 : Prop :=
  ∀ r m : ℕ, ∃ D M : ℕ, 1 ≤ D ∧ 1 ≤ M ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → Odd N → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → 1 ≤ S.card →
      (∀ a d : ℕ, 0 < d → a ∈ S → a + d ∈ S → a + 2 * d ∈ S → a + 3 * d ∈ S → False) →
      (let f : ℤ → ℝ := fun x => (if 0 < x ∧ x.toNat ∈ S then (1 : ℝ) else 0) -
          (if 0 < x ∧ x ≤ (N : ℤ) then (S.card : ℝ) / N else 0)
       ((1 : ℝ) / (2 : ℝ) ^ m) * ((S.card : ℝ) / N) ^ (2 ^ r) * (N : ℝ) / 6 ≤
         (((Finset.Icc (-(N : ℤ)) N).filter (fun a =>
           ((1 : ℝ) / (2 : ℝ) ^ m) * ((S.card : ℝ) / N) ^ (2 ^ r) * (N : ℝ) ^ 3 / 6 ≤
           ∑ b ∈ Finset.Icc (-(N : ℤ)) N, (∑ x ∈ Finset.Icc (1 : ℤ) N,
             f x * f (x + a) * f (x + b) * f (x + a + b)) ^ 2)).card : ℝ)) →
      (S.card : ℝ) ≤ (M : ℝ) * ((N : ℝ) * Real.log N ^ (-(1 / (D : ℝ))))

theorem main : H1 → H2 → OMA.R_Erdos3_erdos_3_variants_green_tao_R2_H2_R1.H2 := by
  intro h1 h2
  rcases h1 with ⟨hκ_dyad, hK_dyad, hS_props⟩
  intro K κ hκ
  rcases hκ_dyad κ hκ with ⟨m, hm⟩
  rcases hK_dyad K with ⟨r, hr⟩
  rcases h2 r m with ⟨D, M, hD, hM, N₀, hN₀⟩
  refine ⟨1 / (D : ℝ), by positivity, (M : ℝ), by positivity, max N₀ 2, ?_⟩
  intro N hN hOdd S hS hAP4 hU3
  have hN_ge : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  rcases hS_props N S hN2 hS with ⟨hdens, hzero⟩
  by_cases hSc : S.card = 0
  · exact hzero (1 / (D : ℝ)) (M : ℝ) (by positivity) hSc
  · have hSpos : 1 ≤ S.card := Nat.one_le_iff_ne_zero.mpr hSc
    apply hN₀ N hN_ge hN2 hOdd S hS hSpos hAP4
    dsimp only at hU3 ⊢
    have hdens_nonneg : 0 ≤ (S.card : ℝ) / N := by positivity
    have hpow : ((S.card : ℝ) / N) ^ (2 ^ r) ≤ ((S.card : ℝ) / N) ^ K :=
      pow_le_pow_of_le_one hdens_nonneg hdens hr
    have hcoeff : ((1 : ℝ) / (2 : ℝ) ^ m) * ((S.card : ℝ) / N) ^ (2 ^ r) ≤
        κ * ((S.card : ℝ) / N) ^ K := by
      calc ((1 : ℝ) / (2 : ℝ) ^ m) * ((S.card : ℝ) / N) ^ (2 ^ r)
          ≤ κ * ((S.card : ℝ) / N) ^ (2 ^ r) :=
            mul_le_mul_of_nonneg_right hm (pow_nonneg hdens_nonneg _)
        _ ≤ κ * ((S.card : ℝ) / N) ^ K :=
            mul_le_mul_of_nonneg_left hpow hκ.le
    have hLHS : ((1 : ℝ) / (2 : ℝ) ^ m) * ((S.card : ℝ) / N) ^ (2 ^ r) * (N : ℝ) / 6 ≤
        κ * ((S.card : ℝ) / N) ^ K * (N : ℝ) / 6 := by
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
      linarith [mul_le_mul_of_nonneg_right hcoeff hN0]
    have hsub :
        (Finset.Icc (-(N : ℤ)) N).filter (fun a =>
          κ * ((S.card : ℝ) / N) ^ K * (N : ℝ) ^ 3 / 6 ≤
            ∑ b ∈ Finset.Icc (-(N : ℤ)) N, (∑ x ∈ Finset.Icc (1 : ℤ) N,
              ((if 0 < x ∧ x.toNat ∈ S then (1 : ℝ) else 0) -
                if 0 < x ∧ x ≤ (N : ℤ) then (S.card : ℝ) / N else 0) *
              ((if 0 < x + a ∧ (x + a).toNat ∈ S then (1 : ℝ) else 0) -
                if 0 < x + a ∧ x + a ≤ (N : ℤ) then (S.card : ℝ) / N else 0) *
              ((if 0 < x + b ∧ (x + b).toNat ∈ S then (1 : ℝ) else 0) -
                if 0 < x + b ∧ x + b ≤ (N : ℤ) then (S.card : ℝ) / N else 0) *
              ((if 0 < x + a + b ∧ (x + a + b).toNat ∈ S then (1 : ℝ) else 0) -
                if 0 < x + a + b ∧ x + a + b ≤ (N : ℤ) then (S.card : ℝ) / N else 0)) ^ 2) ⊆
        (Finset.Icc (-(N : ℤ)) N).filter (fun a =>
          ((1 : ℝ) / (2 : ℝ) ^ m) * ((S.card : ℝ) / N) ^ (2 ^ r) * (N : ℝ) ^ 3 / 6 ≤
            ∑ b ∈ Finset.Icc (-(N : ℤ)) N, (∑ x ∈ Finset.Icc (1 : ℤ) N,
              ((if 0 < x ∧ x.toNat ∈ S then (1 : ℝ) else 0) -
                if 0 < x ∧ x ≤ (N : ℤ) then (S.card : ℝ) / N else 0) *
              ((if 0 < x + a ∧ (x + a).toNat ∈ S then (1 : ℝ) else 0) -
                if 0 < x + a ∧ x + a ≤ (N : ℤ) then (S.card : ℝ) / N else 0) *
              ((if 0 < x + b ∧ (x + b).toNat ∈ S then (1 : ℝ) else 0) -
                if 0 < x + b ∧ x + b ≤ (N : ℤ) then (S.card : ℝ) / N else 0) *
              ((if 0 < x + a + b ∧ (x + a + b).toNat ∈ S then (1 : ℝ) else 0) -
                if 0 < x + a + b ∧ x + a + b ≤ (N : ℤ) then (S.card : ℝ) / N else 0)) ^ 2) := by
      intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      refine ⟨ha.1, le_trans ?_ ha.2⟩
      have hN3 : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
      linarith [mul_le_mul_of_nonneg_right hcoeff hN3]
    have hcard : (((Finset.Icc (-(N : ℤ)) N).filter _).card : ℝ) ≤
        (((Finset.Icc (-(N : ℤ)) N).filter _).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    exact le_trans hLHS (le_trans hU3 hcard)

end OMA.R_Erdos3_erdos_3_variants_green_tao_R2_H2_R1_H2_R1

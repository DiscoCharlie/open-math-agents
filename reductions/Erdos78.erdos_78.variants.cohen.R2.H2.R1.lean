import OMAReductions.R_Erdos78_erdos_78_variants_cohen_R2

open Filter Real ComplexityTheory Erdos78

namespace OMA.R_Erdos78_erdos_78_variants_cohen_R2_H2_R1

def H1 : Prop :=
  (∀ δ : ℝ, 0 < δ → δ < 1 → ∃ k : ℕ, 1 ≤ k ∧ (1 : ℝ) / (2 : ℝ) ^ k ≤ δ) ∧
  (∀ (m : ℕ) (f : List Bool → Bool) (w : (Fin m → Bool) → ℝ),
    (∑ z : Fin m → Bool, w z) = 1 →
    |(∑ z : Fin m → Bool, if f (List.ofFn z) = true then w z else 0) - 1 / 2| ≤ 1 / 4 →
    ∀ b : Bool, (1 / 4 : ℝ) ≤ ∑ z : Fin m → Bool, if f (List.ofFn z) = b then w z else 0) ∧
  (∀ (m : ℕ) (G : Finset (Fin m)) (δ : ℝ), 2 ≤ m → 0 < δ →
    ((m - G.card : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 - δ) → G.Nonempty)

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ f : List Bool → Bool, IsPolyTime f ∧
    ∀ᶠ m : ℕ in atTop, ∀ (G : Finset (Fin m)) (w : (Fin m → Bool) → ℝ),
      G.Nonempty →
      (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
      ((m - G.card : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 - (1 : ℝ) / (2 : ℝ) ^ k) →
      (∀ I ⊆ G, I.card ≤ (m.log2 + 1) ^ 19 → ∀ a : Fin m → Bool,
        (∑ z : Fin m → Bool, if ∀ i ∈ I, z i = a i then w z else 0) =
          (1 / 2 : ℝ) ^ I.card) →
      |(∑ z : Fin m → Bool, if f (List.ofFn z) = true then w z else 0) - 1 / 2| ≤ 1 / 4

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_cohen_R2.H2 := by
  intro h1 h2
  rcases h1 with ⟨hdyad, hbias, hGne⟩
  intro δ hδ0 hδ1
  rcases hdyad δ hδ0 hδ1 with ⟨k, hk1, hk_le⟩
  rcases h2 k hk1 with ⟨f, hf, hev⟩
  refine ⟨f, hf, ?_⟩
  filter_upwards [hev, Filter.eventually_ge_atTop 2] with m hm hm2
  intro G w hw0 hw1 hG hI
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hG' : ((m - G.card : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 - (1 : ℝ) / (2 : ℝ) ^ k) :=
    le_trans hG (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith))
  have hne : G.Nonempty := hGne m G ((1 : ℝ) / (2 : ℝ) ^ k) hm2 (by positivity) hG'
  exact hbias m f w hw1 (hm G w hne hw0 hw1 hG' hI)

end OMA.R_Erdos78_erdos_78_variants_cohen_R2_H2_R1

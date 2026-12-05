import OMAReductions.R_Erdos3_erdos_3_variants_leng_sah_sawhney_R1_H1_R1_H1_R1

open Finset
open scoped Classical

namespace OMA.R_Erdos3_erdos_3_variants_leng_sah_sawhney_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ x : ℝ, 0 < x → ∃ m : ℕ, (1 : ℝ) / (2 : ℝ) ^ m ≤ x

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ a b : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
      ∀ (N : ℕ) (A : Finset ℕ), 3 ≤ N → 0 < A.card → A ⊆ Icc 1 N →
        let S := Icc 1 N
        let δ := (A.card : ℝ) / N
        let loss := C * (1 + Real.log ((N : ℝ) / A.card)) ^ D
        let f (x : ℕ) : ℝ := if x ∈ A then 1 else 0
        let L := 2 ^ k * N + 1
        let r := k - 1
        let ap (p : ℕ × ℕ × ℕ) := (range p.2.2).image (fun i => p.1 + i * p.2.1)
        Real.exp (Real.exp loss) < (N : ℝ) →
        ∃ (g : ℕ → ℝ) (P : Finset (ℕ × ℕ × ℕ)),
          (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ (∀ x ∉ S, g x = 0) ∧
          (∀ V : Set ℝ, ∑ x ∈ S.filter (fun x => g x ∈ V), f x =
            ∑ x ∈ S.filter (fun x => g x ∈ V), g x) ∧
          (P : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint ap ∧ P.biUnion ap ⊆ S ∧
          ((S \ P.biUnion ap).card : ℝ) ≤ ((1 : ℝ) / (2 : ℝ) ^ b) * δ ^ (k + 1) * N ∧
          (∀ p ∈ P, 0 < p.2.1 ∧ (N : ℝ) ^ Real.exp (-loss) ≤ (p.2.2 : ℝ) ∧
            ∀ x ∈ ap p, ∀ y ∈ ap p, g x = g y) ∧
          (∑ x : ZMod L, ∑ t : Fin r → ZMod L, ∏ ω : Fin r → Bool,
            (f - g) (x + ∑ i : Fin r, if ω i then t i else 0).val) / ((L : ℝ) ^ k)
            ≤ ((1 : ℝ) / (2 : ℝ) ^ a) * δ ^ (k * 2 ^ r)

theorem main : H1 → H2 →
    OMA.R_Erdos3_erdos_3_variants_leng_sah_sawhney_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hk θ β hθ hβ
  rcases h1 θ hθ with ⟨a, ha⟩
  rcases h1 β hβ with ⟨b, hb⟩
  rcases h2 k hk a b with ⟨C, hC, D, hbody⟩
  refine ⟨C, hC, D, ?_⟩
  intro N A hN hA hsub
  dsimp only
  intro hexp
  specialize hbody N A hN hA hsub
  dsimp only at hbody
  rcases hbody hexp with ⟨g, P, h01, hsupp, havg, hdisj, hbi, hrem, hP, hgow⟩
  have hδ0 : (0 : ℝ) ≤ (A.card : ℝ) / N := by positivity
  refine ⟨g, P, h01, hsupp, havg, hdisj, hbi, ?_, hP, ?_⟩
  · have hmul : (0 : ℝ) ≤ ((A.card : ℝ) / N) ^ (k + 1) * (N : ℝ) := by positivity
    calc ((Icc 1 N \ P.biUnion (fun p => (range p.2.2).image (fun i => p.1 + i * p.2.1))).card : ℝ)
        ≤ ((1 : ℝ) / (2 : ℝ) ^ b) * ((A.card : ℝ) / N) ^ (k + 1) * N := hrem
      _ = ((1 : ℝ) / (2 : ℝ) ^ b) * (((A.card : ℝ) / N) ^ (k + 1) * N) := by ring
      _ ≤ β * (((A.card : ℝ) / N) ^ (k + 1) * N) := mul_le_mul_of_nonneg_right hb hmul
      _ = β * ((A.card : ℝ) / N) ^ (k + 1) * N := by ring
  · have hmul : (0 : ℝ) ≤ ((A.card : ℝ) / N) ^ (k * 2 ^ (k - 1)) := by positivity
    exact le_trans hgow (mul_le_mul_of_nonneg_right ha hmul)

end OMA.R_Erdos3_erdos_3_variants_leng_sah_sawhney_R1_H1_R1_H1_R1_H1_R1

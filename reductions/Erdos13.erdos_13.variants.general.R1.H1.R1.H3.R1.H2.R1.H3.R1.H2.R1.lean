import OMAReductions.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1_H3_R1

open Finset
open scoped Classical

namespace OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → r = 3 ∨ (4 ≤ r ∧ r ≤ 10) ∨ 11 ≤ r

def H2 : Prop :=
  ∀ V C W D : ℕ, 0 < V → 0 < W → ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 (4 * m) → m + K < A.card →
    (∀ j < m, m - j < (A.filter fun a => 4 * j < a).card) →
    2 * (Ioc (3 * m) (4 * m) ∩ A).card ≤ m →
    4 * (Ioc (3 * m) (4 * m) ∩ A).card ≤ 2 * m →
    m < 865 * (A.filter (fun a => 3 * a < 4 * m)).card →
    m < 13 * (A.filter (fun a => 3 ∣ a)).card →
    m < 5 * (A.filter (fun a => 2 ∣ a)).card →
    m ≤ V * (A.filter (fun a => 4 * m < 377916808 * a ∧ (5 * a ≤ 4 * m ∨ (217 * a < 200 * m ∧ 5 ∣ a)))).card + C →
    m ≤ W * (A.filter (fun a => a % 4 = 2)).card + D →
    ∃ a ∈ A, ∃ b : Fin 3 → ℕ, (∀ i, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i, b i

def H3 : Prop :=
  ∀ r : ℕ, 4 ≤ r → r ≤ 10 → ∀ V C W D : ℕ, 0 < V → 0 < W → ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 ((r + 1) * m) → m + K < A.card →
    (∀ j < m, m - j < (A.filter fun a => (r + 1) * j < a).card) →
    2 * (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m →
    (r + 1) * (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ 2 * m →
    m < (24 * r * r * (r + 1) + 1) * (A.filter (fun a => r * a < (r + 1) * m)).card →
    m < (3 * r + 4) * (A.filter (fun a => 3 ∣ a)).card →
    m < (r + 2) * (A.filter (fun a => 2 ∣ a)).card →
    m ≤ V * (A.filter (fun a => ((4 * r - 1) * (r + 1) + 1) * a ≤ (4 * r - 1) * ((r + 1) * m))).card + C →
    m ≤ W * (A.filter (fun a => a % 4 = 2)).card + D →
    ∃ a ∈ A, ∃ b : Fin r → ℕ, (∀ i, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i, b i

def H4 : Prop :=
  ∀ r : ℕ, 11 ≤ r → r < 2 ^ (2 ^ 102 : ℕ) → ∀ V C W D : ℕ, 0 < V → 0 < W → ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 ((r + 1) * m) → m + K < A.card →
    (∀ j < m, m - j < (A.filter fun a => (r + 1) * j < a).card) →
    2 * (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m →
    (r + 1) * (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ 2 * m →
    m < (24 * r * r * (r + 1) + 1) * (A.filter (fun a => r * a < (r + 1) * m)).card →
    m < (3 * r + 4) * (A.filter (fun a => 3 ∣ a)).card →
    m < (r + 2) * (A.filter (fun a => 2 ∣ a)).card →
    m ≤ V * (A.filter (fun a => (r + 2) * a ≤ (r + 1) * m)).card + C →
    m ≤ W * (A.filter (fun a => a % 4 = 2)).card + D →
    ∃ a ∈ A, ∃ b : Fin r → ℕ, (∀ i, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i, b i

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  intro r hr3 hrtop V C W D hV hW
  rcases h1 r hr3 with rfl | ⟨hr4, hr10⟩ | hr11
  · clear hrtop
    rcases h2 V C W D hV hW with ⟨K, hK⟩
    refine ⟨K, fun m A h1' h2' h3' h4' h5' h6' h7' h8' h9' h10' => ?_⟩
    simp only [↓reduceIte] at h9'
    exact hK m A h1' h2' h3' h4' h5' h6' h7' h8' h9' h10'
  · clear hrtop
    rcases h3 r hr4 hr10 V C W D hV hW with ⟨K, hK⟩
    refine ⟨K, fun m A h1' h2' h3' h4' h5' h6' h7' h8' h9' h10' => ?_⟩
    have hne3 : r ≠ 3 := by omega
    have hlt11 : ¬ 11 ≤ r := by omega
    simp only [hne3, hlt11, ↓reduceIte] at h9'
    exact hK m A h1' h2' h3' h4' h5' h6' h7' h8' h9' h10'
  · rcases h4 r hr11 hrtop V C W D hV hW with ⟨K, hK⟩
    refine ⟨K, fun m A h1' h2' h3' h4' h5' h6' h7' h8' h9' h10' => ?_⟩
    have hne3 : r ≠ 3 := by clear hrtop; omega
    simp only [hne3, hr11, ↓reduceIte] at h9'
    exact hK m A h1' h2' h3' h4' h5' h6' h7' h8' h9' h10'

end OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1

import OMAReductions.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R1_H1_R1

open Filter Real ComplexityTheory Erdos78 Polynomial

namespace OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (j u v : ℕ), u < 2 ^ 3 ^ j → v < 2 ^ 3 ^ j → u ≠ v →
    AdjoinRoot.mk (X ^ 3 ^ j - C 2 : (ZMod 13)[X])
      ((∑ i ∈ Finset.range (3 ^ j), if u.testBit i then X ^ i else 0) -
       (∑ i ∈ Finset.range (3 ^ j), if v.testBit i then X ^ i else 0)) ≠ 0

def H2 : Prop :=
  ∃ M : ℕ, 1 ≤ M ∧ ∀ᶠ j : ℕ in atTop, ∀ S : Finset ℕ,
    (∀ u ∈ S, u < 2 ^ 3 ^ j) →
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      let α := AdjoinRoot.mk (X ^ 3 ^ j - C 2 : (ZMod 13)[X])
        ((∑ i ∈ Finset.range (3 ^ j), if u.testBit i then X ^ i else 0) -
         (∑ i ∈ Finset.range (3 ^ j), if v.testBit i then X ^ i else 0))
      α ≠ 0 ∧ IsSquare α) →
    S.card < M * 3 ^ j

theorem main : H1 → H2 →
    OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2
  rcases h2 with ⟨M, hM, hev⟩
  refine ⟨(M : ℝ), by positivity, ?_⟩
  filter_upwards [hev] with j hj
  intro S hS hsq
  have hlt : S.card < M * 3 ^ j :=
    hj S hS (fun u hu v hv huv => ⟨h1 j u v (hS u hu) (hS v hv) huv, hsq u hu v hv huv⟩)
  exact_mod_cast hlt

end OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R1_H1_R1_H1_R1

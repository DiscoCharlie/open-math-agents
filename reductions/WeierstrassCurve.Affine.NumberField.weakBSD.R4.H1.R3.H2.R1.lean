import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3
import Mathlib

/-!
# Quadratic vs Higher-Degree Split for Hasse–Weil Meromorphic Continuation (`NumberField.weakBSD.R4.H1.R3.H2.R1`)

We deepen `OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3.H2` (Hasse–Weil meromorphic
continuation over number fields `K` of degree `[K : ℚ] > 1`) by separating quadratic number fields
(`[K : ℚ] = 2`, where modularity is known over real quadratic fields by Freitas–Le Hung–Siksek)
from higher-degree number fields (`[K : ℚ] ≥ 3`):

1. **Quadratic Primitive-Generator & Degree Dichotomy (`H1`)**: for every number field `K` with
   `1 < Module.finrank ℚ K`:
   - either `Module.finrank ℚ K = 2` (and there exists `α : K` outside `range (algebraMap ℚ K)`
     whose minimal polynomial over `ℚ` has degree `2`, generating `K = ℚ(α)`),
   - or `3 ≤ Module.finrank ℚ K`.
2. **Quadratic Core (`H2`)**: Hasse–Weil meromorphic continuation for elliptic curves over
   quadratic number fields (`Module.finrank ℚ K = 2`) equipped with a degree-`2` primitive element.
3. **Higher-Degree Core (`H3`)**: Hasse–Weil meromorphic continuation for elliptic curves over
   number fields of degree `3 ≤ Module.finrank ℚ K`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3_H2_R1

open WeierstrassCurve HasseWeil

/-- Exact degree dichotomy `[K : ℚ] = 2` (with an explicit quadratic generator `minpoly ℚ α` of
degree `2`) versus `3 ≤ [K : ℚ]` for every number field `K` of degree `> 1`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    1 < Module.finrank ℚ K →
    (Module.finrank ℚ K = 2 ∧ ∃ α : K, (minpoly ℚ α).natDegree = 2) ∨
    3 ≤ Module.finrank ℚ K

/-- Quadratic number field core (`[K : ℚ] = 2`) with an explicit quadratic primitive generator. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    Module.finrank ℚ K = 2 →
    (∃ α : K, (minpoly ℚ α).natDegree = 2) →
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- Higher-degree number field core (`3 ≤ [K : ℚ]`). -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    3 ≤ Module.finrank ℚ K →
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3.H2 := by
  intro hsplit hquad hhigh K _ _ _ hgt E hE
  rcases hsplit K hgt with ⟨h2, hgen⟩ | h3
  · exact @hquad K _ _ _ h2 hgen E hE
  · exact @hhigh K _ _ _ h3 E hE

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3_H2_R1

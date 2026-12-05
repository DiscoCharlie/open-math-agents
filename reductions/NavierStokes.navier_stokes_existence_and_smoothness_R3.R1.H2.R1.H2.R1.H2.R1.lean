import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Time-Translation Symmetry & Compact-Prefix / Unit-Window Split for 3D Navier–Stokes (`NavierStokes.R3.R1.H2.R1.H2.R1.H2.R1`)

We deepen `OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1.H2`
(uniform `L³` control on long finite horizons `T > 1` for smooth divergence-free solutions of
the 3D incompressible Navier–Stokes equations) via **time-translation symmetry** by `t₀ = T - 1`:

1. **Time-Shift PDE Invariance & Horizon Gluing (`H1`)**: for any `T > 1`, setting `t₀ = T - 1 > 0`
   and defining the shifted fields `w x s := v x (s + t₀)` and `q x s := p x (s + t₀)`:
   - `(w, q)` satisfies the 3D incompressible Navier–Stokes PDE, `∇⬝ (w · s) = 0`, `ContDiffOn ℝ ∞`
     on `univ ×ˢ Ico 0 1`, and uniform `H^m` (`eLpNorm ... 2`) bounds on `[0, T']` for every `T' < 1`;
   - any uniform `L³` bound on the compact prefix `[0, T - 1]` combined with any uniform `L³` bound
     on the shifted unit blowup window `[0, 1)` glues via `max C₁ C₂` to a uniform `L³` bound on
     `[0, T)`.
2. **Compact-Prefix & Unit-Horizon Blowup Core (`H2`, `H3`)**: separates boundedness on the
   strictly subcritical compact prefix `[0, T - 1]` (`H2`) from uniform `L³` control on the
   unit blowup window `[0, 1)` (`H3`, with no `T > 1` parameter).
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1_H2_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian

/-- Time-translation invariance of the 3D Navier–Stokes PDE, incompressibility, smoothness, and
subcritical Sobolev bounds under shifting `[T - 1, T)` to `[0, 1)`, together with `L³` gluing. -/
def H1 : Prop :=
  (∀ (T : ℝ), 1 < T → ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
    ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
        Δ (v · t) x - gradient (p · t) x) ∧
      (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧
      ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
      ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
        eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
    let w : ℝ³ → ℝ → ℝ³ := fun x s => v x (s + (T - 1))
    let q : ℝ³ → ℝ → ℝ := fun x s => p x (s + (T - 1))
    (∀ x, ∀ s ∈ Ico (0 : ℝ) 1, derivWithin (w x ·) (Ici 0) s + fderiv ℝ (w · s) x (w x s) =
        Δ (w · s) x - gradient (q · s) x) ∧
      (∀ x, ∀ s ∈ Ico (0 : ℝ) 1, ∇⬝ (w · s) x = 0) ∧
      ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ico (0 : ℝ) 1) ∧ ContDiffOn ℝ ∞ (↿q) (univ ×ˢ Ico (0 : ℝ) 1) ∧
      ∀ m : ℕ, ∀ T' < (1 : ℝ), ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) T',
        eLpNorm (iteratedFDeriv ℝ m (w · s)) 2 volume ≤ ENNReal.ofReal C) ∧
  (∀ (T : ℝ) (v : ℝ³ → ℝ → ℝ³), 1 < T →
    (∃ C₁ : ℝ, ∀ t ∈ Icc (0 : ℝ) (T - 1), eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C₁) →
    (∃ C₂ : ℝ, ∀ s ∈ Ico (0 : ℝ) 1, eLpNorm (v · (s + (T - 1))) 3 volume ≤ ENNReal.ofReal C₂) →
    ∃ C : ℝ, ∀ t ∈ Ico (0 : ℝ) T, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C)

/-- Compact-prefix `L³` control on `[0, T - 1]` (strictly before the horizon `T`). -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ T > (0 : ℝ), 1 < T → ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      ∃ C₁ : ℝ, ∀ t ∈ Icc (0 : ℝ) (T - 1), eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C₁

/-- Unit-horizon `[0, 1)` `L³` blowup-prevention core for shifted smooth solutions. -/
def H3 : Prop :=
  ∀ (w : ℝ³ → ℝ → ℝ³) (q : ℝ³ → ℝ → ℝ),
    ((∀ x, ∀ s ∈ Ico (0 : ℝ) 1, derivWithin (w x ·) (Ici 0) s + fderiv ℝ (w · s) x (w x s) =
        Δ (w · s) x - gradient (q · s) x) ∧
      (∀ x, ∀ s ∈ Ico (0 : ℝ) 1, ∇⬝ (w · s) x = 0) ∧
      ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ico (0 : ℝ) 1) ∧ ContDiffOn ℝ ∞ (↿q) (univ ×ˢ Ico (0 : ℝ) 1) ∧
      ∀ m : ℕ, ∀ T' < (1 : ℝ), ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) T',
        eLpNorm (iteratedFDeriv ℝ m (w · s)) 2 volume ≤ ENNReal.ofReal C) →
    ∃ C₂ : ℝ, ∀ s ∈ Ico (0 : ℝ) 1, eLpNorm (w · s) 3 volume ≤ ENNReal.ofReal C₂

theorem main : H1 → H2 → H3 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨hshift, hglue⟩ hpref hunit u₀ hu₀ T hT hT1 v p ⟨hpde, hdiv, hinit, hcv, hcp, hsob⟩
  have h1 := hpref u₀ hu₀ T hT hT1 v p ⟨hpde, hdiv, hinit, hcv, hcp, hsob⟩
  have hshifted := hshift T hT1 v p ⟨hpde, hdiv, hcv, hcp, hsob⟩
  have h2 := hunit (fun x s => v x (s + (T - 1))) (fun x s => p x (s + (T - 1))) hshifted
  exact hglue T v hT1 h1 h2

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1_H2_R1

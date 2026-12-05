import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1_H2_R1

/-!
Proof of `NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H2.R1.H2.R1.H2.R1.H1`.

1. **Time-shift PDE invariance (`t₀ = T - 1 > 0`)**:
   - Because `s ∈ Ico 0 1` implies `0 < s + t₀`, `Ici (0 : ℝ)` is a neighborhood of `s + t₀`, so
     `derivWithin (v x ·) (Ici 0) (s + t₀) = deriv (v x ·) (s + t₀)`.
   - The map `s ↦ v x (s + t₀)` is differentiable at `s` (from `ContDiffOn ℝ ∞ (↿v)` on
     `univ ×ˢ Ico 0 T`, since `univ ×ˢ Ico 0 T` is open in `ℝ³ × ℝ`? No, at `s = 0` it uses
     `Ici 0`; specifically `s + t₀ ∈ Ioo 0 T`, which IS open in `ℝ`, so `v x ·` is differentiable
     at `s + t₀`!). Hence `derivWithin (fun s => v x (s + t₀)) (Ici 0) s = deriv (fun s => v x (s + t₀)) s
     = deriv (v x ·) (s + t₀) = derivWithin (v x ·) (Ici 0) (s + t₀)`!
   - Smoothness `ContDiffOn ℝ ∞` transfers by composition with the smooth translation
     `(x, s) ↦ (x, s + t₀)` mapping `univ ×ˢ Ico 0 1` into `univ ×ˢ Ico 0 T`.
   - Sobolev `L²` bounds on `[0, T']` (`T' < 1`) follow from those on `[0, T' + t₀]` (`T' + t₀ < T`).
2. **Horizon gluing**: for `t ∈ Ico 0 T`, either `t ≤ T - 1` (bounded by `C₁`) or `T - 1 ≤ t < T`,
   in which case `s := t - (T - 1) ∈ Ico 0 1` and `s + (T - 1) = t` (bounded by `C₂`), giving
   `eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal (max C₁ C₂)`.
-/

namespace OMA.P_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1_H2_R1_H1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian Topology

private lemma derivWithin_shift_eq {f : ℝ → ℝ³} {T s : ℝ} (hT1 : 1 < T) (hs : s ∈ Ico (0 : ℝ) 1)
    (hdiff : DifferentiableAt ℝ f (s + (T - 1))) :
    derivWithin (fun u => f (u + (T - 1))) (Ici (0 : ℝ)) s =
      derivWithin f (Ici (0 : ℝ)) (s + (T - 1)) := by
  have hpos : (0 : ℝ) < s + (T - 1) := by linarith [hs.1]
  have hnhds : Ici (0 : ℝ) ∈ 𝓝 (s + (T - 1)) :=
    Filter.mem_of_superset (Ioi_mem_nhds hpos) Ioi_subset_Ici_self
  have hrhs : derivWithin f (Ici (0 : ℝ)) (s + (T - 1)) = deriv f (s + (T - 1)) :=
    derivWithin_of_mem_nhds hnhds
  have hcomp_diff : DifferentiableAt ℝ (fun u => f (u + (T - 1))) s :=
    hdiff.comp s (differentiableAt_id.add_const (T - 1))
  have hlhs : derivWithin (fun u => f (u + (T - 1))) (Ici (0 : ℝ)) s =
      deriv (fun u => f (u + (T - 1))) s :=
    hcomp_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici (0 : ℝ) s hs.1)
  rw [hlhs, hrhs, deriv_comp_add_const]

private lemma time_slice_differentiableAt {v : ℝ³ → ℝ → ℝ³} {T s : ℝ} (x : ℝ³)
    (hT1 : 1 < T) (hs : s ∈ Ico (0 : ℝ) 1)
    (hcv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T)) :
    DifferentiableAt ℝ (v x ·) (s + (T - 1)) := by
  have hmem : (x, s + (T - 1)) ∈ (univ : Set ℝ³) ×ˢ Ioo (0 : ℝ) T :=
    ⟨mem_univ x, by linarith [hs.1], by linarith [hs.2]⟩
  have hsub : (univ : Set ℝ³) ×ˢ Ioo (0 : ℝ) T ⊆ (univ : Set ℝ³) ×ˢ Ico (0 : ℝ) T :=
    prod_mono Subset.rfl Ioo_subset_Ico_self
  have hopen : IsOpen ((univ : Set ℝ³) ×ˢ Ioo (0 : ℝ) T) := isOpen_univ.prod isOpen_Ioo
  have hcd_at : ContDiffAt ℝ ∞ (↿v) (x, s + (T - 1)) :=
    (hcv.mono hsub).contDiffAt (hopen.mem_nhds hmem)
  have hdiff_prod : DifferentiableAt ℝ (↿v) (x, s + (T - 1)) :=
    hcd_at.differentiableAt (by simp)
  have harg : DifferentiableAt ℝ (fun t : ℝ => (x, t)) (s + (T - 1)) :=
    (differentiableAt_const x).prodMk differentiableAt_id
  exact hdiff_prod.comp (s + (T - 1)) harg

private lemma shift_invariance (T : ℝ) (hT1 : 1 < T) (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ)
    (h : (∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
        Δ (v · t) x - gradient (p · t) x) ∧
      (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧
      ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
      ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
        eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) :
    let w : ℝ³ → ℝ → ℝ³ := fun x s => v x (s + (T - 1))
    let q : ℝ³ → ℝ → ℝ := fun x s => p x (s + (T - 1))
    (∀ x, ∀ s ∈ Ico (0 : ℝ) 1, derivWithin (w x ·) (Ici 0) s + fderiv ℝ (w · s) x (w x s) =
        Δ (w · s) x - gradient (q · s) x) ∧
      (∀ x, ∀ s ∈ Ico (0 : ℝ) 1, ∇⬝ (w · s) x = 0) ∧
      ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ico (0 : ℝ) 1) ∧ ContDiffOn ℝ ∞ (↿q) (univ ×ˢ Ico (0 : ℝ) 1) ∧
      ∀ m : ℕ, ∀ T' < (1 : ℝ), ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) T',
        eLpNorm (iteratedFDeriv ℝ m (w · s)) 2 volume ≤ ENNReal.ofReal C := by
  obtain ⟨hpde, hdiv, hcv, hcp, hsob⟩ := h
  have htr_smooth : ContDiff ℝ ∞ (fun z : ℝ³ × ℝ => (z.1, z.2 + (T - 1))) :=
    contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  have htr_maps : MapsTo (fun z : ℝ³ × ℝ => (z.1, z.2 + (T - 1)))
      (univ ×ˢ Ico (0 : ℝ) 1) (univ ×ˢ Ico (0 : ℝ) T) := by
    rintro ⟨x, s⟩ ⟨_, hs0, hs1⟩
    exact ⟨mem_univ x, by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x s hs
    have ht : s + (T - 1) ∈ Ico (0 : ℝ) T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hdiff := time_slice_differentiableAt x hT1 hs hcv
    rw [derivWithin_shift_eq hT1 hs hdiff]
    exact hpde x (s + (T - 1)) ht
  · intro x s hs
    exact hdiv x (s + (T - 1)) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · exact hcv.comp htr_smooth.contDiffOn htr_maps
  · exact hcp.comp htr_smooth.contDiffOn htr_maps
  · intro m T' hT'
    obtain ⟨C, hC⟩ := hsob m (T' + (T - 1)) (by linarith)
    refine ⟨C, fun s hs => hC (s + (T - 1)) ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

private lemma glue_l3 (T : ℝ) (v : ℝ³ → ℝ → ℝ³) (_hT1 : 1 < T)
    (h1 : ∃ C₁ : ℝ, ∀ t ∈ Icc (0 : ℝ) (T - 1), eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C₁)
    (h2 : ∃ C₂ : ℝ, ∀ s ∈ Ico (0 : ℝ) 1, eLpNorm (v · (s + (T - 1))) 3 volume ≤ ENNReal.ofReal C₂) :
    ∃ C : ℝ, ∀ t ∈ Ico (0 : ℝ) T, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C := by
  obtain ⟨C₁, hC₁⟩ := h1
  obtain ⟨C₂, hC₂⟩ := h2
  refine ⟨max C₁ C₂, fun t ht => ?_⟩
  rcases le_or_gt t (T - 1) with hle | hgt
  · exact (hC₁ t ⟨ht.1, hle⟩).trans (ENNReal.ofReal_le_ofReal (le_max_left C₁ C₂))
  · have hs : t - (T - 1) ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
    have hst : t - (T - 1) + (T - 1) = t := by ring
    have hb := hC₂ (t - (T - 1)) hs
    rw [hst] at hb
    exact hb.trans (ENNReal.ofReal_le_ofReal (le_max_right C₁ C₂))

end OMA.P_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1_H2_R1.H1 :=
  ⟨OMA.P_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1_H2_R1_H1.shift_invariance,
   OMA.P_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1_H2_R1_H1.glue_l3⟩

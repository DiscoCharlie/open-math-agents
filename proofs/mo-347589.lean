import OMAStatements.S_mo_347589

namespace OMA.P_mo_347589
open OMA.S_mo_347589 Set
open scoped ContDiff

noncomputable def pr (k n : ℕ) (h : k ≤ n) : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.castLE h j)

noncomputable def inc (k n : ℕ) : (Fin k → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => if h : i.1 < k then ContinuousLinearMap.proj (⟨i.1, h⟩ : Fin k) else 0

lemma pr_inc {k n : ℕ} (h : k ≤ n) (y : Fin k → ℝ) : pr k n h (inc k n y) = y := by funext j; simp [pr, inc]
lemma inc_zero {k n : ℕ} (y : Fin k → ℝ) (i : Fin n) (hi : k ≤ i.1) : inc k n y i = 0 := by simp [inc, Nat.not_lt.2 hi]
lemma inc_pr {k n : ℕ} (h : k ≤ n) (z : Fin n → ℝ) (hz : ∀ i : Fin n, k ≤ i.1 → z i = 0) : inc k n (pr k n h z) = z := by
  funext i; by_cases hi : i.1 < k <;> simp [pr, inc, hi, Fin.castLE, fun h' => hz i (Nat.not_lt.1 h')]

lemma spivak_to_milnor {n k : ℕ} (h : k ≤ n) (M : Set (Fin n → ℝ)) (hS : IsSpivakManifold k M) : IsMilnorManifold k M := fun p hp => by
  obtain ⟨U, V, hU, hV, hpU, f, g, hf, hg, _, _, hgf, hfg, him⟩ := hS p hp
  have key : ∀ x ∈ M ∩ U, f x ∈ V ∩ {y | ∀ i : Fin n, k ≤ i.1 → y i = 0} := fun x hx => him ▸ mem_image_of_mem f hx
  refine ⟨U, hU, hpU, inc k n ⁻¹' V, hV.preimage (inc k n).continuous, fun x => pr k n h (f x), fun y => g (inc k n y),
    fun x hx => by show inc k n (pr k n h (f x)) ∈ V; rw [inc_pr h _ (key x hx).2]; exact (key x hx).1,
    fun y hy => by
      obtain ⟨x, hx, hxy⟩ : inc k n y ∈ f '' (M ∩ U) := him.symm ▸ ⟨hy, inc_zero y⟩
      show g (inc k n y) ∈ M ∩ U; rwa [← hxy, hgf x hx.2],
    fun x hx => by show g (inc k n (pr k n h (f x))) = x; rw [inc_pr h _ (key x hx).2]; exact hgf x hx.2,
    fun y hy => by show pr k n h (f (g (inc k n y))) = y; rw [hfg _ hy, pr_inc],
    fun x hx => ⟨U, hU, hx.2, fun x => pr k n h (f x), (pr k n h).contDiff.comp_contDiffOn hf, fun _ _ => rfl⟩,
    fun y hy => ⟨inc k n ⁻¹' V, hV.preimage (inc k n).continuous, hy, fun y => g (inc k n y),
      hg.comp (inc k n).contDiff.contDiffOn (fun _ hy => hy), fun _ _ => rfl⟩⟩

lemma milnor_to_spivak {n k : ℕ} (h : k ≤ n) (M : Set (Fin n → ℝ)) (hMil : IsMilnorManifold k M) : IsSpivakManifold k M := fun p hp => by
  obtain ⟨W, hW, hpW, V, hV, φ, ψ, hφ, hψ, hψφ, hφψ, sφ, sψ⟩ := hMil p hp
  have hpMW : p ∈ M ∩ W := ⟨hp, hpW⟩
  set q := φ p; have hqV : q ∈ V := hφ hpMW
  obtain ⟨U1, hU1, hpU1, F, hF, hFφ⟩ := sφ p hpMW
  obtain ⟨V1, hV1, hqV1, G, hG, hGψ⟩ := sψ q hqV
  have hGq : G q = p := by rw [hGψ q ⟨hqV, hqV1⟩]; exact hψφ p hpMW
  have hFp : F p = q := hFφ p ⟨hpMW, hpU1⟩
  set V2 := (V ∩ V1) ∩ G ⁻¹' (U1 ∩ W)
  have hV2 : IsOpen V2 := (hG.continuousOn.mono inter_subset_right).isOpen_inter_preimage (hV.inter hV1) (hU1.inter hW)
  have hqV2 : q ∈ V2 := ⟨⟨hqV, hqV1⟩, by show G q ∈ U1 ∩ W; rw [hGq]; exact ⟨hpU1, hpW⟩⟩
  have hGM : ∀ y ∈ V2, G y ∈ M ∩ W := fun y hy => by rw [hGψ y hy.1]; exact hψ hy.1.1
  have hFG : ∀ y ∈ V2, F (G y) = y := fun y hy => by rw [hFφ (G y) ⟨hGM y hy, hy.2.1⟩, hGψ y hy.1]; exact hφψ y hy.1.1
  set A := fderiv ℝ G q; set B := fderiv ℝ F p
  have hFd : HasFDerivAt F B p := ((hF.contDiffAt (hU1.mem_nhds hpU1)).differentiableAt (by simp)).hasFDerivAt
  have hGd : HasFDerivAt G A q := ((hG.contDiffAt (hV1.mem_nhds hqV1)).differentiableAt (by simp)).hasFDerivAt
  have hBA : ∀ y, B (A y) = y := by
    have h1 : HasFDerivAt (F ∘ G) (B.comp A) q := (hGq.symm ▸ hFd).comp q hGd
    have h2 : HasFDerivAt (F ∘ G) (ContinuousLinearMap.id ℝ (Fin k → ℝ)) q :=
      (hasFDerivAt_id q).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hV2.mem_nhds hqV2) hFG)
    intro y; simpa using congrArg (fun L => L y) (h1.unique h2)
  have ⟨N, hN1, hN2⟩ : ∃ N : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ), (∀ x, pr k n h (N x) = 0) ∧ ∀ x, B x = 0 → N x = 0 → x = 0 := by
    have rk (C : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (hC : Function.Surjective C) : Module.finrank ℝ (LinearMap.ker C) + k = n := by
      have h1 := LinearMap.finrank_range_add_finrank_ker C
      rw [LinearMap.range_eq_top.2 hC, finrank_top] at h1
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1; omega
    have e : LinearMap.ker (B : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ)) ≃ₗ[ℝ] LinearMap.ker ((pr k n h : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ)) :=
      LinearEquiv.ofFinrankEq _ _ (by have := rk _ fun y => ⟨A y, hBA y⟩; have := rk _ fun y => ⟨inc k n y, pr_inc h y⟩; omega)
    have hP : ∀ x, ((LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) - (A : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ)).comp (B : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ))) x ∈
        LinearMap.ker (B : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ)) := fun x => by simp [LinearMap.mem_ker, hBA]
    refine ⟨LinearMap.toContinuousLinearMap ((Submodule.subtype _).comp (e.toLinearMap.comp (LinearMap.codRestrict _ _ hP))), fun _ => by simp, fun x hBx hNx => ?_⟩
    have h1 : e (LinearMap.codRestrict _ _ hP x) = 0 := Subtype.ext (by simpa using hNx)
    simpa [hBx] using congrArg Subtype.val (e.map_eq_zero_iff.1 h1)
  set T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := (inc k n).comp B + N.comp (ContinuousLinearMap.id ℝ (Fin n → ℝ) - A.comp B)
  have hTinj : Function.Injective (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := (injective_iff_map_eq_zero _).2 fun x hx => by
    have hx' : inc k n (B x) + N (x - A (B x)) = 0 := by simpa [T] using hx
    have hBx : B x = 0 := by have := congrArg (pr k n h) hx'; rwa [map_add, pr_inc, hN1, add_zero, map_zero] at this
    rw [hBx, map_zero, map_zero, zero_add, sub_zero] at hx'; exact hN2 x hBx hx'
  set T' : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := (LinearEquiv.ofInjectiveEndo _ hTinj).toContinuousLinearEquiv
  have hT' : (T' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = T := by ext x i; simp [T']
  set Θ : (Fin n → ℝ) → (Fin n → ℝ) := fun x => inc k n (F x) + N (x - G (F x))
  have hΘd : HasFDerivAt Θ (T' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) p := by
    rw [hT']; exact ((inc k n).hasFDerivAt.comp p hFd).add (N.hasFDerivAt.comp p ((hasFDerivAt_id p).sub ((hFp.symm ▸ hGd).comp p hFd)))
  set S0 := W ∩ (U1 ∩ F ⁻¹' V2)
  have hS0 : IsOpen S0 := hW.inter (hF.continuousOn.isOpen_inter_preimage hU1 hV2)
  have hpS0 : p ∈ S0 := ⟨hpW, hpU1, by show F p ∈ V2; rw [hFp]; exact hqV2⟩
  have hΘsm : ContDiffOn ℝ ∞ Θ S0 := by
    have hFS : ContDiffOn ℝ ∞ F S0 := hF.mono fun x hx => hx.2.1
    exact ((inc k n).contDiff.comp_contDiffOn hFS).add (N.contDiff.comp_contDiffOn (contDiffOn_id.sub (hG.comp hFS fun x hx => hx.2.2.1.2)))
  set S := S0 ∩ (fderiv ℝ Θ) ⁻¹' (range ((↑) : ((Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))))
  have hS : IsOpen S := (hΘsm.continuousOn_fderiv_of_isOpen hS0 (by simp)).isOpen_inter_preimage hS0 ContinuousLinearEquiv.isOpen
  have hpS : p ∈ S := ⟨hpS0, T', hΘd.fderiv.symm⟩
  have hΘat (x : Fin n → ℝ) (hx : x ∈ S0) : ContDiffAt ℝ ∞ Θ x := hΘsm.contDiffAt (hS0.mem_nhds hx)
  set e := (hΘat p hpS0).toOpenPartialHomeomorph Θ hΘd (by simp)
  have hpe : p ∈ e.source := (hΘat p hpS0).mem_toOpenPartialHomeomorph_source hΘd (by simp)
  have he : (e : (Fin n → ℝ) → (Fin n → ℝ)) = Θ := rfl
  have hΘM : ∀ x ∈ M, x ∈ S0 → Θ x = inc k n (F x) := fun x hxM hx => by
    have h1 : F x = φ x := hFφ x ⟨⟨hxM, hx.1⟩, hx.2.1⟩
    have h2 : G (F x) = x := by rw [hGψ _ hx.2.2.1, h1]; exact hψφ x ⟨hxM, hx.1⟩
    simp [Θ, h2]
  have hΘG : ∀ y ∈ V2, Θ (G y) = inc k n y := fun y hy => by simp [Θ, hFG y hy]
  set V3 := (pr k n h) ⁻¹' (V2 ∩ G ⁻¹' (e.source ∩ S))
  have hV3 : IsOpen V3 := ((hG.continuousOn.mono fun y hy => hy.1.2).isOpen_inter_preimage hV2 (e.open_source.inter hS)).preimage (pr k n h).continuous
  refine ⟨(e.source ∩ e ⁻¹' V3) ∩ S, (e.target ∩ e.symm ⁻¹' S) ∩ V3,
    (e.isOpen_inter_preimage hV3).inter hS, (e.isOpen_inter_preimage_symm hS).inter hV3,
    ⟨⟨hpe, by show e p ∈ V3; rw [he, hΘM p hp hpS0, hFp]; exact ⟨by rw [pr_inc]; exact hqV2, by show G (pr k n h (inc k n q)) ∈ e.source ∩ S; rw [pr_inc, hGq]; exact ⟨hpe, hpS⟩⟩⟩, hpS⟩,
    Θ, e.symm, hΘsm.mono fun x hx => hx.2.1,
    fun z ⟨⟨hzt, hx0, L, hL⟩, _⟩ =>
      (e.contDiffAt_symm hzt (by rw [he, hL]; exact ((hΘat _ hx0).differentiableAt (by simp)).hasFDerivAt) (by rw [he]; exact hΘat _ hx0)).contDiffWithinAt,
    fun x ⟨⟨hxs, hxV3⟩, hxS⟩ => ⟨⟨by rw [← he]; exact e.map_source hxs, by show e.symm (Θ x) ∈ S; rw [← he, e.left_inv hxs]; exact hxS⟩, by rwa [← he]⟩,
    fun z ⟨⟨hzt, hzS⟩, hzV3⟩ => ⟨⟨e.map_target hzt, by show e (e.symm z) ∈ V3; rwa [e.right_inv hzt]⟩, hzS⟩,
    fun x hx => by rw [← he]; exact e.left_inv hx.1.1,
    fun z hz => by rw [← he]; exact e.right_inv hz.1.1,
    Subset.antisymm
      (fun z ⟨x, ⟨hxM, ⟨hxs, hxV3⟩, hxS⟩, hz⟩ => hz ▸ ⟨⟨⟨by rw [← he]; exact e.map_source hxs,
        by show e.symm (Θ x) ∈ S; rw [← he, e.left_inv hxs]; exact hxS⟩, by rwa [← he]⟩,
        by rw [hΘM x hxM hxS.1]; exact inc_zero _⟩)
      (fun z ⟨⟨⟨_, _⟩, hy2, hGs, hGS⟩, hzZ⟩ =>
        have hz' : Θ (G (pr k n h z)) = z := by rw [hΘG _ hy2]; exact inc_pr h z hzZ
        ⟨G (pr k n h z), ⟨(hGM _ hy2).1, ⟨hGs, by show e (G (pr k n h z)) ∈ V3; rw [he, hz']; exact ⟨hy2, hGs, hGS⟩⟩, hGS⟩, hz'⟩)⟩

end OMA.P_mo_347589

theorem OMA.solution : type_of% @OMA.S_mo_347589.main := fun _ _ h M =>
  ⟨OMA.P_mo_347589.milnor_to_spivak h M, OMA.P_mo_347589.spivak_to_milnor h M⟩

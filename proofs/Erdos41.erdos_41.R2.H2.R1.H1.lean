import OMAReductions.R_Erdos41_erdos_41_R2_H2_R1

/-!
# Proof of `Erdos41.erdos_41.R2.H2.R1.H1`

Proves the Bolzano–Weierstrass two-cluster-point oscillation theorem: every eventually bounded
non-negative non-convergent real sequence has two strictly separated cluster points `0 ≤ L₁ < L₂`
attained along strictly increasing subsequences `φ, ψ : ℕ → ℕ`.
-/

open Filter Topology in
theorem OMA.solution : OMA.R_Erdos41_erdos_41_R2_H2_R1.H1 := by
  intro a ha_nonneg ha_bdd hnotconv
  rcases ha_bdd with ⟨B, hB⟩
  rw [Filter.eventually_atTop] at hB
  rcases hB with ⟨N₀, hN₀⟩
  let M : ℝ := max B (∑ i ∈ Finset.range N₀, a i)
  have ha_le_M : ∀ n, a n ≤ M := fun n => by
    by_cases hn : N₀ ≤ n
    · exact (hN₀ n hn).trans (le_max_left _ _)
    · push Not at hn
      have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr hn
      exact (Finset.single_le_sum (fun i _ => ha_nonneg i) hmem).trans (le_max_right _ _)
  have ha_mem : ∀ n, a n ∈ Set.Icc (0 : ℝ) M := fun n => ⟨ha_nonneg n, ha_le_M n⟩
  obtain ⟨L₁, hL₁_mem, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq ha_mem
  have hnot_lim₁ : ¬ Tendsto a atTop (𝓝 L₁) := fun h => hnotconv ⟨L₁, h⟩
  rw [Metric.tendsto_atTop] at hnot_lim₁
  push Not at hnot_lim₁
  obtain ⟨ε, hε_pos, hfar⟩ := hnot_lim₁
  -- Build a strictly increasing subsequence η staying at distance ≥ ε from L₁
  have hex_next : ∀ k : ℕ, ∃ n : ℕ, k < n ∧ ε ≤ dist (a n) L₁ := fun k => by
    obtain ⟨n, hn, hdist⟩ := hfar (k + 1)
    exact ⟨n, by omega, hdist⟩
  let η : ℕ → ℕ := Nat.rec (hex_next 0).choose (fun _ prev => (hex_next prev).choose)
  have hη_strict : StrictMono η := strictMono_nat_of_lt_succ fun n => (hex_next (η n)).choose_spec.1
  have hη_far : ∀ n, ε ≤ dist (a (η n)) L₁ := fun n => by
    cases n with
    | zero => exact (hex_next 0).choose_spec.2
    | succ k => exact (hex_next (η k)).choose_spec.2
  obtain ⟨L₂, hL₂_mem, τ, hτ_mono, hτ_lim⟩ :=
    isCompact_Icc.tendsto_subseq (fun n => ha_mem (η n))
  have hψ_mono : StrictMono (η ∘ τ) := hη_strict.comp hτ_mono
  have hdist_lim : Tendsto (fun k => dist (a ((η ∘ τ) k)) L₁) atTop (𝓝 (dist L₂ L₁)) :=
    (continuous_id.dist continuous_const).continuousAt.tendsto.comp hτ_lim
  have hdist_ge : ε ≤ dist L₂ L₁ :=
    ge_of_tendsto hdist_lim (Filter.Eventually.of_forall fun k => hη_far (τ k))
  have hne : L₁ ≠ L₂ := by
    intro heq
    rw [heq, dist_self] at hdist_ge
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨L₁, L₂, φ, η ∘ τ, hL₁_mem.1, hlt, hφ_mono, hψ_mono, hφ_lim, hτ_lim⟩
  · exact ⟨L₂, L₁, η ∘ τ, φ, hL₂_mem.1, hgt, hψ_mono, hφ_mono, hτ_lim, hφ_lim⟩

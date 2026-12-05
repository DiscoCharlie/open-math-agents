import OMAReductions.R_Erdos241_erdos_241_variants_generalization_R1_H2_R1_H1_R1

open Filter Asymptotics

theorem OMA.solution :
    OMA.R_Erdos241_erdos_241_variants_generalization_R1_H2_R1_H1_R1.H1 := by
  intro g hg
  have hM : ∀ k : ℕ, ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      g N ≤ (1 + 1 / ((k : ℝ) + 1)) * (N : ℝ) ^ ((1 : ℝ) / 3) := fun k =>
    Filter.eventually_atTop.mp (hg k)
  let M : ℕ → ℕ := fun k => Classical.choose (hM k)
  have hM_spec : ∀ k N : ℕ, M k ≤ N →
      g N ≤ (1 + 1 / ((k : ℝ) + 1)) * (N : ℝ) ^ ((1 : ℝ) / 3) := fun k =>
    Classical.choose_spec (hM k)
  let T : ℕ → ℕ := fun k => Nat.rec (motive := fun _ => ℕ) (M 0) (fun k prev => max (prev + 1) (M (k + 1))) k
  have hT_ge : ∀ k : ℕ, M k ≤ T k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hT_step : ∀ k : ℕ, T k < T (k + 1) := fun k =>
    lt_of_lt_of_le (Nat.lt_succ_self (T k)) (le_max_left _ _)
  have hT_strict : StrictMono T := strictMono_nat_of_lt_succ hT_step
  have hT_id : ∀ k : ℕ, k ≤ T k := hT_strict.id_le
  let S : ℕ → Finset ℕ := fun N => @Finset.filter ℕ (fun k => T k ≤ N) (fun k => Nat.decLe (T k) N) (Finset.range (N + 1))
  let idx : ℕ → ℕ := fun N => (S N).card
  let ε : ℕ → ℝ := fun N => if idx N = 0 then 0 else 1 / (idx N : ℝ)
  refine ⟨ε, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / c)
    rw [Filter.eventually_atTop]
    refine ⟨T K, fun N hN => ?_⟩
    have hsub : Finset.range (K + 1) ⊆ S N := by
      intro k hk
      rw [Finset.mem_range] at hk
      simp only [S, Finset.mem_filter, Finset.mem_range]
      have hTk : T k ≤ T K := hT_strict.monotone (by omega)
      have hk_le : k ≤ T k := hT_id k
      exact ⟨by omega, le_trans hTk hN⟩
    have hidx : K + 1 ≤ idx N := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_range] at this
    have hidx_ne : idx N ≠ 0 := by omega
    have hε_eq : ε N = 1 / (idx N : ℝ) := if_neg hidx_ne
    rw [hε_eq, Real.norm_of_nonneg (by positivity), norm_one, mul_one]
    have hK_lt : 1 / c < (idx N : ℝ) := by
      have h1 : (K : ℝ) < (idx N : ℝ) := by exact_mod_cast (by omega : K < idx N)
      linarith
    have hidx_pos : (0 : ℝ) < (idx N : ℝ) := by positivity
    rw [div_le_iff₀ hidx_pos]
    have := (div_lt_iff₀ hc).mp hK_lt
    linarith
  · rw [Filter.eventually_atTop]
    refine ⟨T 0, fun N hN => ?_⟩
    have h0mem : 0 ∈ S N := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.succ_pos N, hN⟩
    have hidx_pos : 0 < idx N := Finset.card_pos.mpr ⟨0, h0mem⟩
    have hidx_ne : idx N ≠ 0 := by omega
    have hT_le : T (idx N - 1) ≤ N := by
      by_contra hgt
      have hsub : S N ⊆ Finset.range (idx N - 1) := by
        intro k hk
        simp only [S, Finset.mem_filter, Finset.mem_range] at hk
        rw [Finset.mem_range]
        by_contra hge
        have hle : idx N - 1 ≤ k := by omega
        have := hT_strict.monotone hle
        omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range] at hcard
      change idx N ≤ idx N - 1 at hcard
      omega
    have hbound := hM_spec (idx N - 1) N (le_trans (hT_ge (idx N - 1)) hT_le)
    have hε_eq : ε N = 1 / (((idx N - 1 : ℕ) : ℝ) + 1) := by
      dsimp only [ε]
      rw [if_neg hidx_ne]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ idx N), Nat.cast_one]
      ring
    rwa [hε_eq]

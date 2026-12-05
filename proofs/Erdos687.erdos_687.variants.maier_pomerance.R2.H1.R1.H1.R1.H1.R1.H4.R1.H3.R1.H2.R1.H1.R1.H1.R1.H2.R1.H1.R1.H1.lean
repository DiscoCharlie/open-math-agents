import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Filter
open scoped Topology

theorem OMA.solution :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro U R hU hratio
  have hU_pos : ∀ᶠ z in atTop, 0 < U z := hU.eventually_gt_atTop 0
  have hrat_band : ∀ᶠ z in atTop, (198 : ℝ) / 100 ≤ R z / U z ∧ R z / U z ≤ 202 / 100 := by
    have hball : Set.Ioo ((198 : ℝ) / 100) (202 / 100) ∈ 𝓝 (2 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hratio.eventually hball] with z hz
    exact ⟨hz.1.le, hz.2.le⟩
  have hev : ∀ᶠ z in atTop, 0 < U z ∧ 0 < R z ∧ (198 : ℝ) / 100 ≤ R z / U z ∧ R z / U z ≤ 202 / 100 := by
    filter_upwards [hU_pos, hrat_band] with z hUz ⟨hlo, hhi⟩
    have hRz : 0 < R z := by
      have h1 : (198 : ℝ) / 100 * U z ≤ R z := (le_div_iff₀ hUz).mp hlo
      linarith
    exact ⟨hUz, hRz, hlo, hhi⟩
  refine ⟨?_, hev⟩
  rw [Filter.tendsto_atTop_atTop]
  intro B
  have hU_ge : ∀ᶠ z in atTop, B ≤ U z := hU.eventually_ge_atTop B
  rcases Filter.eventually_atTop.mp (hev.and hU_ge) with ⟨Z, hZ⟩
  refine ⟨Z, fun z hz => ?_⟩
  rcases hZ z hz with ⟨⟨hUz, _, hlo, _⟩, hBU⟩
  have h1 : (198 : ℝ) / 100 * U z ≤ R z := (le_div_iff₀ hUz).mp hlo
  linarith

import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

open Filter Finset Real MeasureTheory Set ENNReal
open scoped Classical ENNReal Topology

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ U R : ℝ → ℝ, Tendsto U atTop atTop → Tendsto (fun z => R z / U z) atTop (𝓝 2) →
    Tendsto R atTop atTop ∧
    ∀ᶠ z in atTop, 0 < U z ∧ 0 < R z ∧ (198 : ℝ) / 100 ≤ R z / U z ∧ R z / U z ≤ 202 / 100

def H2 : Prop :=
 let g := exp eulerMascheroniConstant; let e := ENNReal.ofReal
 (∀ D : ℝ → ℕ → ℝ → ℝ, (∀ s u, D s 0 u = 1) → (∀ s n x, D s (n+1) x = 1 + s * ∫ t in (1:ℝ)..max 1 x, D s n (t-1)/max 1 t) →
 let d := fun s u => D s ⌈u⌉₊ u; let p := d (-1); let A := 2*g;
 let L := fun s : ℝ => 1 - (if s ≤ 2 then 0 else A*(d 1 (s-1)-p (s-1))/(2*s));
 let V := fun s : ℝ => A*(d 1 (s-1)+p (s-1))/(2*s) - 1;
 (∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧ ∀ s : ℝ, 1 ≤ s → δ*(L s+V s) < L s ∧ L s < (1-δ)*(L s+V s) ∧ δ*(L s+V s) < V s ∧ V s < (1-δ)*(L s+V s)) ∧
 Tendsto L atTop (𝓝 0) ∧ Tendsto V atTop (𝓝 0) ∧ (∀ s, 0 < p s) ∧ Antitone p ∧ Tendsto p atTop (𝓝 0) ∧
 (∀ c : ℝ, ∃ T : ℝ, 2 ≤ T ∧ ∀ u : ℝ, T ≤ u → c ≤ p (u-1)/(u*p u)) ∧ ∀ c : ℝ, ∃ K : ℝ, 0 < K ∧ ∃ T : ℝ, 2 ≤ T ∧ ∀ u : ℝ, T ≤ u → p u ≤ K*exp (-c*u)) →
 (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (P : ℕ → Measure ℝ), P 0 = Measure.dirac 0 → (∀ n, P (n+1) = (P n).conv μ) →
 (∀ a r : ℝ, μ {x : ℝ | ∃ k : ℤ, x = a + k*r} ≠ 1) → MemLp id 2 μ → 0 < (∫ x, x ∂μ) → (∫⁻ x, e (exp (-(1*x))) ∂μ) < 1 →
 ((∀ H : ℝ → ℝ, Continuous H → (∑' k : ℤ, ⨆ x ∈ Icc (k:ℝ) (k+1), ‖H x‖ₑ) ≠ ∞ →
 Tendsto (fun y : ℝ => ∑' n : ℕ, ∫ s, H (y-s) ∂P n) atTop (𝓝 ((∫ x, H x)/(∫ x, x ∂μ)))) ∧
 ∀ ell : ℝ, ∃ C : ℝ, ∀ y, Measure.sum P (Icc y (y+ell)) ≤ e C)) → let Q := Bool → ℕ → Bool → ℝ → ℝ → ℝ≥0∞
 ∃ q : ℝ → ℝ → Q, ∃ M : ℝ, 0 < M ∧ M ≤ 8 ∧ (∀ a b j n i s R, (if i = true then (95:ℝ)/100 else 198/100) ≤ s → 0 < R →
 q a b j 0 i s R = (if i = j ∧ R ∈ Icc a b ∧ 2*s < R then 1 else 0) ∧
 q a b j (n+1) i s R = ∫⁻ t in Ici (if i then max 2 (s-1) else s-1), e (1/(t+1)) * q a b j n (!i) t (R*t/(t+1))) ∧
 ∀ a b : ℝ, a ≤ b → ∀ j : Bool, ∀ U R : ℝ → ℝ, Tendsto U atTop atTop → Tendsto R atTop atTop → Tendsto (fun z => R z/U z) atTop (𝓝 2) →
 (∀ᶠ z in atTop, 0 < U z ∧ 0 < R z ∧ (198:ℝ)/100 ≤ R z/U z ∧ R z/U z ≤ 202/100) →
 Tendsto (fun z => e ((U z)^2) * (∑' n : ℕ, q a b j n false (R z/U z) (R z))) atTop
 (𝓝 (e (∫ r in a..b, if j then g/M*(max 0 (r-2))^2/2 else g/M*max 0 r*max 0 (r/2-2))))

theorem main : H1 → H2 →
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 hA hB
  dsimp only [H2] at h2
  rcases h2 hA hB with ⟨q, M, hM0, hM8, hrec, hlim⟩
  refine ⟨q, M, hM0, hM8, hrec, ?_⟩
  intro a b hab j U R hU hratio
  rcases h1 U R hU hratio with ⟨hR, hev⟩
  exact hlim a b hab j U R hU hR hratio hev

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

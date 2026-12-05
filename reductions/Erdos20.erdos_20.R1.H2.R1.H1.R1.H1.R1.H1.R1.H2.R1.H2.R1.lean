import OMAReductions.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

open scoped Classical

namespace OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (m L : ℕ) (cap : ℝ), 2 ≤ L → 0 ≤ cap →
    cap + 4 * (Nat.clog 2 L : ℝ) < 4 * (m : ℝ) →
    1 ≤ Nat.clog 2 L ∧ 2 ≤ m

def H2 : Prop :=
 (∃ (m L : ℕ) (cap : ℝ) (nv ne : Fin L → ℕ) (src dst : ∀ a, Fin (ne a) → Fin (nv a))
 (width : ∀ a, Fin (ne a) → ℕ) (attach : ∀ a, Fin 2 × Bool → Fin (nv a))
 (pos : ∀ a, Fin (nv a) → EuclideanSpace ℝ (Fin 2))
 (tbl : ∀ a (v : Fin (nv a)), (∀ e : {e : Fin (ne a) // src a e = v ∨ dst a e = v}, Fin (width a e.1) → Bool) →
 (∀ _ : {p : Fin 2 × Bool // attach a p = v}, Fin m → Bool) → ℂ),
 2 ≤ L ∧ 2 ≤ m ∧ 0 ≤ cap ∧ 1 ≤ Nat.clog 2 L ∧ (∀ a v, ‖pos a v‖ ≤ 1) ∧
 (∀ a p, pos a (attach a p) = if p.2 then -EuclideanSpace.single p.1 1 else EuclideanSpace.single p.1 1) ∧
 (∀ a, ∑ e : Fin (ne a), (width a e : ℝ) * dist (pos a (src a e)) (pos a (dst a e)) ≤ cap) ∧
 cap + 4 * (Nat.clog 2 L : ℝ) < 4 * (m : ℝ) ∧
 ∀ x : Fin 2 × Bool → Fin m → Bool, (if ∀ i : Fin 2, x (i, false) = x (i, true) then (1 : ℂ) else 0) =
 ∑ a : Fin L, ∑ z : ∀ e : Fin (ne a), Fin (width a e) → Bool, ∏ v : Fin (nv a), tbl a v (fun e => z e.1) (fun p => x p.1)) →
 ∃ (ε : ℝ) (A b : ℕ) (j : ℕ → ℕ) (f : ∀ n, MvPolynomial (Fin n × Bool) ℂ),
 0 < ε ∧ 0 < A ∧ 0 < b ∧ (∀ n, 2 ≤ j n) ∧ (∀ n, (f n).IsHomogeneous n) ∧
 (∀ᶠ n : ℕ in Filter.atTop, j n ≤ A * n ^ b) ∧
 (∀ n, ∃ p : Fin (j n) × Fin (j n) → (Fin n × Bool) ⊕ ℂ,
 f n = MvPolynomial.aeval (fun e => Sum.elim MvPolynomial.X MvPolynomial.C (p e))
 (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (j n)) => σ.IsCycleOn Set.univ),
 ∏ i : Fin (j n), (MvPolynomial.X (i, σ i) : MvPolynomial (Fin (j n) × Fin (j n)) ℂ))) ∧
 ∀ᶠ n : ℕ in Filter.atTop, ∀ (s : ℕ) (g : Fin s → MvPolynomial (Fin n × Bool) ℂ),
 (∀ i, ∃ p q : MvPolynomial (Fin n × Bool) ℂ, (p.totalDegree ≤ 1 ∨ ∃ a < i, p = g a) ∧
 (q.totalDegree ≤ 1 ∨ ∃ a < i, q = g a) ∧ (g i = p + q ∨ g i = p * q)) →
 (∃ i, MvPolynomial.homogeneousComponent n (g i) = f n) → (2 : ℝ) ^ (n : ℝ) ^ ε ≤ (s : ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  rintro ⟨m, L, cap, nv, ne, src, dst, width, attach, pos, tbl, hL, _, hpos, hatt, hcap, hlt, hval⟩
  have hcap0 : 0 ≤ cap := by
    have h0 := hcap ⟨0, by omega⟩
    have hnn : 0 ≤ ∑ e : Fin (ne ⟨0, by omega⟩),
        (width ⟨0, by omega⟩ e : ℝ) * dist (pos ⟨0, by omega⟩ (src ⟨0, by omega⟩ e))
          (pos ⟨0, by omega⟩ (dst ⟨0, by omega⟩ e)) :=
      Finset.sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) dist_nonneg
    linarith
  rcases h1 m L cap hL hcap0 hlt with ⟨hclog, hm2⟩
  exact h2 ⟨m, L, cap, nv, ne, src, dst, width, attach, pos, tbl,
    hL, hm2, hcap0, hclog, hpos, hatt, hcap, hlt, hval⟩

end OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

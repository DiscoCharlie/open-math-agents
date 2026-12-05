import OMAReductions.R_Erdos159_erdos_159_R1_H1_R1_H2_R1_H2_R1

open SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n m G S hn hdeg
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    rcases hdeg x hx with ⟨_, hlo, hhi⟩
    set s := Nat.sqrt n
    have h1 : 4 * s < n := by omega
    have h2 : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
    have h3 : 3 ≤ s := by nlinarith
    omega
  · by_cases hne : S.Nonempty
    · rcases hne with ⟨x, hx⟩
      rcases hdeg x hx with ⟨hS, _, hhi⟩
      set d := (S.filter (G.Adj x)).card
      have h4 : 4 * (d + 1) ≤ n + 3 := by omega
      calc S.card ≤ 16 * n * (d + 1) := hS
        _ = 4 * n * (4 * (d + 1)) := by ring
        _ ≤ 4 * n * (n + 3) := Nat.mul_le_mul_left _ h4
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

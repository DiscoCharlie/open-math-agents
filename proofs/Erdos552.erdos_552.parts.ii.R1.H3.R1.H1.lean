import OMAReductions.R_Erdos552_erdos_552_parts_ii_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos552_erdos_552_parts_ii_R1_H3_R1.H1 := by
  classical
  intro n
  have hex : ∃ q : ℕ, q.Prime ∧ n ≤ q ^ 2 := by
    rcases Nat.exists_infinite_primes (Nat.sqrt n + 1) with ⟨q, hq_ge, hq_prime⟩
    refine ⟨q, hq_prime, ?_⟩
    have hlt := Nat.lt_succ_sqrt n
    nlinarith
  let p := Nat.find hex
  have hp_spec : p.Prime ∧ n ≤ p ^ 2 := Nat.find_spec hex
  have hmin : ∀ r : ℕ, r.Prime → n ≤ r ^ 2 → p ≤ r :=
    fun r hr hr2 => Nat.find_min' hex ⟨hr, hr2⟩
  have hlb : Nat.sqrt n ≤ p := by
    have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    nlinarith [hp_spec.2]
  have hub : p ≤ 2 * (Nat.sqrt n + 1) := by
    rcases Nat.exists_prime_lt_and_le_two_mul (Nat.sqrt n + 1) (Nat.succ_ne_zero _) with
      ⟨q, hq_prime, hq_gt, hq_le⟩
    have hq2 : n ≤ q ^ 2 := by
      have hlt := Nat.lt_succ_sqrt n
      nlinarith
    exact le_trans (hmin q hq_prime hq2) hq_le
  exact ⟨p, hp_spec.1, hp_spec.2, hmin, hlb, hub⟩

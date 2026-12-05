import OMAReductions.R_Erdos687_erdos_687_variants_iwaniec_R2_H1_R1

open Filter

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_iwaniec_R2_H1_R1.H1 := by
  rintro ⟨X₀, _, hX⟩
  refine eventually_atTop.mpr ⟨X₀, fun x hx a => ?_⟩
  let a' : ℕ → ℕ := fun p => a p % p
  have ha' : ∀ p ∈ (x / 2).primesLE, a' p < p := by
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
    exact Nat.mod_lt (a p) hp_prime.pos
  exact hX x hx a' ha'

import OMAStatements.S_oeis_a362552

namespace OMA.S_oeis_a362552

private def hit (x y : ℕ) : Prop := ∃ p, p ∈ x.primeFactors ∧ p ∈ y.primeFactors

private theorem mem_pre {x n : ℕ} : x ∈ pre n ↔ ∃ i < n, a i = x := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    simp only [pre, List.mem_append, List.mem_singleton, ih, show next (pre n) = a n from rfl]
    refine ⟨fun h => h.elim (fun ⟨i, hi, he⟩ => ⟨i, by omega, he⟩) (fun he => ⟨n, by omega, he.symm⟩),
      fun ⟨i, hi, h⟩ => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (fun hlt => Or.inl ⟨i, hlt, h⟩) (fun he => Or.inr (he ▸ h.symm))⟩

private def eligible (n m : ℕ) : Prop :=
  0 < m ∧ m ∉ pre (n + 2) ∧ m.primeFactors ≠ (a (n + 1)).primeFactors ∧ (hit m (a (n + 1)) ↔ ¬ hit m (a n))

private theorem next_eq (n : ℕ) (h0 : 0 < a n) (h1 : 0 < a (n + 1)) : a (n + 2) = sInf {m | eligible n m} := by
  have hlen (k : ℕ) : (pre k).length = k := by induction k with | zero => rfl | succ k ih => simp [pre, ih]
  have hit_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : hit x y ↔ 1 < Nat.gcd x y :=
    ⟨fun ⟨p, hp, hq⟩ => lt_of_lt_of_le (Nat.prime_of_mem_primeFactors hp).one_lt
        (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq))),
     fun h => by
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd x y ≠ 1 by omega)
      exact ⟨p, hp.mem_primeFactors (hd.trans (Nat.gcd_dvd_left _ _)) hx.ne', hp.mem_primeFactors (hd.trans (Nat.gcd_dvd_right _ _)) hy.ne'⟩⟩
  rw [a, next, hlen, if_neg (by omega)]; congr 1; ext m
  have hl (k : ℕ) : (pre (k + 1)).getLastD 0 = a k := by simp [pre, a]
  simp only [Set.mem_ofPred_eq, eligible, hl, show (pre (n + 2)).dropLast = pre (n + 1) by simp [pre]]
  by_cases hm : 0 < m
  · rw [hit_iff hm h0, hit_iff hm h1]
  · simp [hm]

private theorem exists_eligible {n : ℕ} (hd : (a (n + 1)).primeFactors ≠ (a n).primeFactors) : ∃ m, eligible n m := by
  classical
  have hside : ∃ p, p.Prime ∧ (p ∈ (a (n + 1)).primeFactors ↔ p ∉ (a n).primeFactors) := by
    by_contra! hn; apply hd; ext p
    by_cases hp : p.Prime
    · specialize hn p hp; tauto
    · simp [Nat.mem_primeFactors, hp]
  obtain ⟨p, hp, hpbit⟩ := hside
  obtain ⟨q, hqB, hq⟩ := Nat.exists_infinite_primes ((pre (n + 2)).sum + 1)
  have big {x : ℕ} (hx : x ∈ pre (n + 2)) : x < q := lt_of_lt_of_le (Nat.lt_succ_of_le (List.le_sum_of_mem hx)) hqB
  have qa : q ∉ (a n).primeFactors := fun h => not_le_of_gt (big (mem_pre.mpr ⟨n, by omega, rfl⟩)) (Nat.le_of_mem_primeFactors h)
  have qb : q ∉ (a (n + 1)).primeFactors := fun h => not_le_of_gt (big (mem_pre.mpr ⟨n + 1, by omega, rfl⟩)) (Nat.le_of_mem_primeFactors h)
  have hs : (p * q).primeFactors = {p, q} := by rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero]; simp [hp, hq]
  refine ⟨p * q, Nat.mul_pos hp.pos hq.pos,
    fun h => not_le_of_gt (big h) (Nat.le_of_dvd (Nat.mul_pos hp.pos hq.pos) (dvd_mul_left q p)),
    by rw [hs]; exact fun h => qb (h ▸ by simp),
    by simpa only [hit, hs, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, qa, qb, or_false] using hpbit⟩

private theorem consecutive (n : ℕ) : 0 < a n ∧ 0 < a (n + 1) ∧ (a (n + 1)).primeFactors ≠ (a n).primeFactors := by
  induction n with
  | zero => simp [a, pre, next, Nat.prime_two]
  | succ n ih =>
    have hh : eligible n (a (n + 2)) := by rw [next_eq n ih.1 ih.2.1]; exact csInf_mem (exists_eligible ih.2.2)
    exact ⟨ih.2.1, hh.1, hh.2.2.1⟩

private theorem chosen (n : ℕ) : eligible n (a (n + 2)) := by
  have h := consecutive n; rw [next_eq n h.1 h.2.1]; exact csInf_mem (exists_eligible h.2.2)

private theorem greedy {n m : ℕ} (h : eligible n m) : a (n + 2) ≤ m := by
  rw [next_eq n (consecutive n).1 (consecutive n).2.1]; exact csInf_le' (show m ∈ {m | eligible n m} from h)

private theorem injective_a : Function.Injective a := by
  have dist (i j : ℕ) (h : i < j) : a i ≠ a j := by
    rcases j with _ | _ | j
    · omega
    · obtain rfl : i = 0 := (by omega)
      simp [a, pre, next]
    · exact fun he => (chosen j).2.1 (mem_pre.mpr ⟨i, h, he⟩)
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (dist i j hij h).elim
  · exact hij
  · exact (dist j i hij h.symm).elim

private theorem grows (m : ℕ) : ∃ N, ∀ n ≥ N, m < a n := by
  obtain ⟨B, hB⟩ := ((Set.finite_Iic m).preimage injective_a.injOn).bddAbove
  refine ⟨B + 1, fun n hn => ?_⟩; by_contra! h; have := hB (show n ∈ a ⁻¹' Set.Iic m from h); omega

private def eventually (P : ℕ → Prop) : Prop := ∃ N, ∀ n ≥ N, P n

private theorem settles {m : ℕ} (hm : 0 < m) (missing : ∀ n, a n ≠ m) :
    eventually (fun n => hit m (a n)) ∨ eventually (fun n => ¬ hit m (a n)) := by
  classical
  obtain ⟨N, hN⟩ := grows m
  have step (n : ℕ) (hn : N ≤ n) (h : hit m (a n)) : hit m (a (n + 1)) := by
    by_contra hnHit
    have ⟨p, hp, _⟩ := h
    have he : eligible n m :=
      ⟨hm, fun h => by obtain ⟨i, _, hi⟩ := mem_pre.mp h; exact missing i hi,
        fun he => hnHit ⟨p, hp, he ▸ hp⟩, by simp [h, hnHit]⟩
    exact not_le_of_gt (hN (n + 2) (by omega)) (greedy he)
  by_cases hex : ∃ n ≥ N, hit m (a n)
  · obtain ⟨n, hn, hh⟩ := hex
    refine Or.inl ⟨n, fun k hk => ?_⟩
    induction k, hk using Nat.le_induction with
    | base => exact hh
    | succ k hk ih => exact step k (hn.trans hk) ih
  · exact Or.inr ⟨N, fun n hn h => hex ⟨n, hn, h⟩⟩

private theorem hit_mul {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) : hit (x * y) z ↔ hit x z ∨ hit y z := by
  simp only [hit, Nat.primeFactors_mul hx.ne' hy.ne', Finset.mem_union]
  exact ⟨fun ⟨p, hp, hz⟩ => hp.imp (fun h => ⟨p, h, hz⟩) (fun h => ⟨p, h, hz⟩),
    fun h => h.elim (fun ⟨p, hp, hz⟩ => ⟨p, Or.inl hp, hz⟩) (fun ⟨p, hp, hz⟩ => ⟨p, Or.inr hp, hz⟩)⟩

private theorem hit_prime {p x : ℕ} (hp : p.Prime) : hit p x ↔ p ∈ x.primeFactors := by
  simp only [hit, hp.primeFactors, Finset.mem_singleton, exists_eq_left]

private theorem no_constant_prime {p : ℕ} (hp : p.Prime) : ¬ eventually (fun n => hit p (a n)) := by
  rintro ⟨N, hN⟩
  have h (n : ℕ) (hn : N ≤ n) : p ∈ (a n).primeFactors := (hit_prime hp).mp (hN n hn)
  exact (chosen N).2.2.2.mp ⟨p, h _ (by omega), h _ (by omega)⟩ ⟨p, h _ (by omega), h _ (by omega)⟩

private def varies (m : ℕ) : Prop := (¬ eventually (fun n => hit m (a n))) ∧ (¬ eventually (fun n => ¬ hit m (a n)))

private theorem support_after {m : ℕ} (hm : 1 < m) (hv : varies m) (N : ℕ) :
    ∃ n ≥ N, (a n).primeFactors = m.primeFactors := by
  let k := (pre N).sum + 1
  have hocc : ∃ n, a n = m ^ (k + 1) := by
    by_contra! hmiss; have hpow := settles (pow_pos (by omega : 0 < m) _) hmiss
    simp only [hit, Nat.primeFactors_pow_succ] at hpow; exact hpow.elim hv.1 hv.2
  obtain ⟨n, he⟩ := hocc
  refine ⟨n, ?_, by rw [he, Nat.primeFactors_pow_succ]⟩
  by_contra! hl
  have hs := List.le_sum_of_mem (mem_pre.mpr ⟨n, hl, rfl⟩ : a n ∈ pre N)
  have hb : k + 1 < m ^ (k + 1) := Nat.lt_pow_self hm; dsimp [k] at hb he; omega

private theorem all_primes_vary {q : ℕ} (hq : q.Prime) : varies q := by
  classical
  have hsome : ∃ p, p.Prime ∧ varies p := by
    by_contra h
    have absent (p : ℕ) (hp : p.Prime) : eventually (fun n => ¬ hit p (a n)) := by
      by_contra hh; exact h ⟨p, hp, no_constant_prime hp, hh⟩
    obtain ⟨N, hN⟩ := absent 2 Nat.prime_two
    let B := (pre (N + 2)).sum + 1; let W := 2 ^ B
    have hBW : B < W := Nat.lt_two_pow_self
    have hW : 0 < W := by omega
    have hWs : W.primeFactors = {2} := by rw [Nat.primeFactors_pow _ (by dsimp [B]; omega), Nat.prime_two.primeFactors]
    have small {x : ℕ} (hx : x ∈ pre (N + 2)) : x < W := lt_trans (Nat.lt_succ_of_le (List.le_sum_of_mem hx)) hBW
    have no2 (n : ℕ) (hn : N ≤ n) : 2 ∉ (a n).primeFactors := fun ht => hN n hn ((hit_prime Nat.prime_two).mpr ht)
    have hbd (n q : ℕ) (hq : q ∈ (a n).primeFactors) : q ≤ W := by
      by_contra! hWq
      let ex : ∃ i, q ∈ (a i).primeFactors := ⟨n, hq⟩; let i := Nat.find ex
      have hiq : q ∈ (a i).primeFactors := Nat.find_spec ex
      have hi : N + 2 ≤ i := by
        by_contra! hl; have := small (mem_pre.mpr ⟨i, hl, rfl⟩); have := Nat.le_of_mem_primeFactors hiq; omega
      let j := i - 2; have hji : j + 2 = i := by dsimp [j]; omega
      have gone (k : ℕ) (hk : k < i) : ¬ hit q (a k) :=
        fun ht => Nat.find_min ex hk ((hit_prime (Nat.prime_of_mem_primeFactors hiq)).mp ht)
      let d := a i / q; have hd : d * q = a i := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hiq)
      have hdpos : 0 < d := Nat.pos_of_ne_zero fun he => by have := (consecutive i).1; simp [he] at hd; omega
      have hqpos := Nat.pos_of_mem_primeFactors hiq
      have ht (k : ℕ) (hk : j ≤ k) (hki : k < i) : hit (d * W) (a k) ↔ hit (a i) (a k) := by
        have hw : ¬ hit W (a k) := by simpa only [hit, hWs, Finset.mem_singleton, exists_eq_left] using no2 k (by omega)
        rw [← hd, hit_mul hdpos hW, hit_mul hdpos hqpos, or_iff_left hw, or_iff_left (gone k hki)]
      have hchosen := chosen j; rw [hji] at hchosen
      have hel : eligible j (d * W) := ⟨Nat.mul_pos hdpos hW,
        fun hm => by
          obtain ⟨k, hk, he⟩ := mem_pre.mp hm
          by_cases hkn : k < N
          · have := small (mem_pre.mpr ⟨k, by omega, rfl⟩); have := Nat.le_mul_of_pos_left W hdpos; omega
          · exact no2 k (by omega) (by rw [he, Nat.primeFactors_mul hdpos.ne' hW.ne', hWs]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)),
        fun he => no2 (j + 1) (by omega) (by rw [← he, Nat.primeFactors_mul hdpos.ne' hW.ne', hWs]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)),
        by rw [ht (j + 1) (by omega) (by omega), ht j le_rfl (by omega)]; exact hchosen.2.2.2⟩
      have hg := greedy hel; rw [hji, ← hd] at hg
      exact not_le_of_gt (Nat.mul_lt_mul_of_pos_left hWq hdpos) hg
    have hunif : ∀ S : Finset ℕ, (∀ p ∈ S, eventually fun n => p ∉ (a n).primeFactors) →
        ∃ N, ∀ n ≥ N, ∀ p ∈ S, p ∉ (a n).primeFactors := fun S => by
      induction S using Finset.induction_on with
      | empty => intro _; exact ⟨0, by simp⟩
      | @insert p S _ ih =>
        intro hS; obtain ⟨M, hM⟩ := hS p (Finset.mem_insert_self _ _)
        obtain ⟨N, hN⟩ := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
        exact ⟨max M N, fun n hn q hq => (Finset.mem_insert.mp hq).elim
          (fun h => h ▸ hM n ((le_max_left _ _).trans hn)) (fun h => hN n ((le_max_right _ _).trans hn) q h)⟩
    obtain ⟨N', hN'⟩ := hunif (Finset.range (W + 1)) fun p _ => by
      by_cases hp : p.Prime
      · simpa only [hit_prime hp] using absent p hp
      · exact ⟨0, fun n _ hm => hp (Nat.prime_of_mem_primeFactors hm)⟩
    obtain ⟨M, hM⟩ := grows 1; let n := max N' M
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (hM n (le_max_right _ _)))
    have hm := hp.mem_primeFactors hd (consecutive n).1.ne'
    exact hN' n (le_max_left _ _) p (Finset.mem_range.mpr (Nat.lt_succ_of_le (hbd n p hm))) hm
  obtain ⟨p, hp, hv⟩ := hsome
  by_cases hpq : p = q
  · exact hpq ▸ hv
  refine ⟨no_constant_prime hq, ?_⟩
  rintro ⟨N, hN⟩
  have hm : 1 < p * q := by have := Nat.le_mul_of_pos_right p hq.pos; have := hp.one_lt; omega
  have same (n : ℕ) (hn : N ≤ n) : hit (p * q) (a n) ↔ hit p (a n) := by rw [hit_mul hp.pos hq.pos, or_iff_left (hN n hn)]
  have hv' : varies (p * q) := ⟨fun ⟨M, hM⟩ => hv.1 ⟨max N M, fun n hn => (same n ((le_max_left _ _).trans hn)).mp (hM n ((le_max_right _ _).trans hn))⟩,
    fun ⟨M, hM⟩ => hv.2 ⟨max N M, fun n hn h => hM n ((le_max_right _ _).trans hn) ((same n ((le_max_left _ _).trans hn)).mpr h)⟩⟩
  obtain ⟨n, hn, he⟩ := support_after hm hv' N
  apply hN n hn; rw [hit_prime hq, he, Nat.primeFactors_mul hp.ne_zero hq.ne_zero]
  exact Finset.mem_union_right _ hq.mem_primeFactors_self

end OMA.S_oeis_a362552

open OMA.S_oeis_a362552 in
theorem OMA.solution : type_of% @OMA.S_oeis_a362552.main :=
  ⟨fun n => (consecutive n).1, injective_a, fun m hm => by
    by_cases hone : m = 1
    · exact ⟨0, by simp [a, pre, next, hone]⟩
    by_contra! h
    rcases settles hm h with ⟨N, hN⟩ | ⟨N, hN⟩
    · obtain ⟨q, hqbig, hq⟩ := Nat.exists_infinite_primes (m + 1)
      obtain ⟨n, hn, he⟩ := support_after hq.one_lt (all_primes_vary hq) N
      obtain ⟨p, hp, hp'⟩ := hN n hn
      rw [he, hq.primeFactors, Finset.mem_singleton] at hp'; subst p
      have := Nat.le_of_mem_primeFactors hp; omega
    · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hone
      obtain ⟨n, hn, he⟩ := support_after hp.one_lt (all_primes_vary hp) N
      exact hN n hn ⟨p, hp.mem_primeFactors hd hm.ne', he.symm ▸ hp.mem_primeFactors_self⟩⟩

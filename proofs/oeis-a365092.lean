import OMAStatements.S_oeis_a365092

namespace OMA.P_a365092
open OMA.S_oeis_a365092

def G : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 9 | 6 => 27 | n + 7 => 2 ^ G (n + 5)

lemma G_rec (n : ℕ) (h : 7 ≤ n) : G n = 2 ^ G (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩; rw [show m + 7 - 2 = m + 5 by omega]; rfl

lemma G_succ : ∀ n, G n + 1 ≤ G (n + 1) := fun n => by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 7 with h | h
    · interval_cases n <;> decide
    · rw [G_rec n h, G_rec (n + 1) (by omega), show n + 1 - 2 = n - 2 + 1 by omega]
      have h1 := Nat.pow_le_pow_right (by norm_num : 2 > 0) (ih (n - 2) (by omega))
      rw [Nat.pow_succ] at h1; have : 0 < 2 ^ G (n - 2) := (by positivity); omega

lemma G_mono {m n : ℕ} (h : m ≤ n) : G m ≤ G n :=
  monotone_nat_of_le_succ (fun k => (Nat.le_succ _).trans (G_succ k)) h

lemma G_ge : ∀ n, n ≤ G n
  | 0 => Nat.zero_le _
  | n + 1 => (Nat.add_le_add_right (G_ge n) 1).trans (G_succ n)

lemma G_two_le {x : ℕ} (h : 2 ≤ G x) : 2 ≤ x := by
  by_contra hx; have : G x ≤ G 1 := G_mono (by omega); have : G 1 = 1 := rfl; omega

lemma G_two_pow (n : ℕ) : 2 ^ G n ≤ G (n + 2) := by (fun_induction G) <;> grind [= G]

lemma G_double {n : ℕ} (hn : 4 ≤ n) : 2 * G n ≤ G (n + 1) := by
  rcases Nat.lt_or_ge n 7 with h | h
  · interval_cases n <;> decide
  · rw [G_rec n h, G_rec (n + 1) (by omega), show n + 1 - 2 = n - 2 + 1 by omega]
    have h1 := Nat.pow_le_pow_right (by norm_num : 2 > 0) (G_succ (n - 2)); rw [Nat.pow_succ] at h1; omega

lemma natMulLePow (x y : ℕ) (hx : 2 ≤ x) (hy : 1 ≤ y) : x * y ≤ x ^ y := by
  induction y with
  | zero => omega
  | succ y ih =>
    rcases Nat.eq_zero_or_pos y with rfl | h0
    · simp
    · have ih' := ih h0; have : x ≤ x ^ y := by nlinarith
      have : 2 * x ^ y ≤ x * x ^ y := Nat.mul_le_mul hx le_rfl
      rw [Nat.pow_succ, mul_add, mul_one]; nlinarith

lemma G_pow : ∀ a b, 2 ≤ a → 2 ≤ b → G a ^ G b ≤ G (a + b) := fun a => by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b ha hb
    rcases Nat.lt_or_ge a 7 with h7 | h7
    · rcases Nat.lt_or_ge b 6 with hb6 | hb6
      · have hbig {x n : ℕ} (hx : x ≤ 2 ^ 64) (hn : 9 ≤ n) : x ≤ G n :=
          hx.trans ((by rw [G_rec 9 (by norm_num), show 9 - 2 = 7 from rfl, show G 7 = 512 by decide]; omega : 2 ^ 64 ≤ G 9).trans (G_mono hn))
        interval_cases a <;> interval_cases b <;> first | exact hbig (by decide) (by omega) | decide
      · rcases Nat.eq_or_lt_of_le ha with rfl | h3
        · rw [show G 2 = 2 from rfl, Nat.add_comm]; exact G_two_pow b
        · have h8 : 8 * G b ≤ G (b + 1) := by
            rcases Nat.lt_or_ge b 7 with h | h
            · interval_cases b <;> decide
            · rw [G_rec b h, G_rec (b + 1) (by omega), show b + 1 - 2 = b - 2 + 1 by omega]
              have := G_double (show 4 ≤ b - 2 by omega); have := G_ge (b - 2)
              have h4 := Nat.pow_le_pow_right (by norm_num : 2 > 0) (show G (b - 2) + 3 ≤ G (b - 2 + 1) by omega)
              rw [Nat.pow_add, show (2 : ℕ) ^ 3 = 8 by norm_num] at h4; omega
          have hm := G_mono (show b + 1 ≤ a + b - 2 by omega)
          calc G a ^ G b ≤ 32 ^ G b := Nat.pow_le_pow_left ((G_mono (show a ≤ 6 by omega)).trans (by decide)) _
            _ = 2 ^ (5 * G b) := (Nat.pow_mul 2 5 (G b)).symm
            _ ≤ 2 ^ G (a + b - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ = G (a + b) := (G_rec (a + b) (by omega)).symm
    · have ih' := ih (a - 2) (by omega) b (by omega) hb
      rw [show a - 2 + b = a + b - 2 by omega] at ih'
      rw [G_rec a h7, G_rec (a + b) (by omega), ← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) ((natMulLePow _ _ ((by omega : 2 ≤ a - 2).trans (G_ge _)) ((by omega : 1 ≤ b).trans (G_ge _))).trans ih')

lemma tower_le : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → l ≠ [] → tower l ≤ G l.sum
  | [], _, h => absurd rfl h
  | [x], _, _ => by show x ^ 1 ≤ G (x + 0); rw [pow_one, add_zero]; exact G_ge x
  | x :: y :: l, hpos, _ => by
      have hx := hpos x List.mem_cons_self
      have hy := hpos y (List.mem_cons_of_mem _ List.mem_cons_self)
      have ih := tower_le (y :: l) (fun z hz => hpos z (List.mem_cons_of_mem _ hz)) (by simp)
      have hs : 1 ≤ (y :: l).sum := by grind
      show x ^ tower (y :: l) ≤ G (x + (y :: l).sum)
      refine (Nat.pow_le_pow_right hx ih).trans ?_
      rcases Nat.lt_or_ge x 2 with h | h
      · rw [show x = 1 by omega, one_pow]; have := G_ge (1 + (y :: l).sum); omega
      · rcases Nat.lt_or_ge (y :: l).sum 2 with h' | h'
        · rw [show (y :: l).sum = 1 by omega, show G 1 = 1 from rfl, pow_one]; have := G_ge (x + 1); omega
        · exact (Nat.pow_le_pow_left (G_ge x) _).trans (G_pow x _ h h')

def wit : ℕ → List ℕ
  | 0 => [] | 1 => [1] | 2 => [2] | 3 => [3] | 4 => [4] | 5 => [3, 2] | 6 => [3, 3] | n + 7 => 2 :: wit (n + 5)

lemma A001144_eq (k : ℕ) (hk : 1 ≤ k) : A001144 k = G k := by
  have hws : ∀ m, 1 ≤ m → (wit m).sum = m ∧ (∀ x ∈ wit m, 0 < x) ∧ tower (wit m) = G m := fun m => by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm; rcases Nat.lt_or_ge m 7 with h7 | h7
      · interval_cases m <;> decide
      · obtain ⟨r, rfl⟩ : ∃ r, m = r + 7 := ⟨m - 7, by omega⟩
        obtain ⟨h1, h2, h3⟩ := ih (r + 5) (by omega) (by omega)
        exact ⟨by simp [wit, h1]; omega, by intro x hx; simp [wit] at hx; rcases hx with rfl | hx <;> [omega; exact h2 x hx],
          by show 2 ^ tower (wit (r + 5)) = 2 ^ G (r + 5); rw [h3]⟩
  refine le_antisymm (Finset.sup_le fun c _ => ?_) ?_
  · have := tower_le c.blocks (fun _ hx => c.blocks_pos hx) (by aesop); rwa [c.blocks_sum] at this
  · obtain ⟨h1, h2, h3⟩ := hws k hk
    exact h3 ▸ Finset.le_sup (f := fun c : Composition k => tower c.blocks) (Finset.mem_univ (⟨wit k, fun hi => h2 _ hi, h1⟩ : Composition k))

lemma f_le_one {n : ℕ} (h : n ≤ 1) : A365092 n = 0 := by grind [A365092]
lemma f_two : A365092 2 = 2 := by simp [A365092]
lemma f_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : A365092 p = A365092 (p - 1) + 1 := by grind only [A365092.eq_def, Nat.prime_def]

lemma f_sum (n : ℕ) (hn : n ≠ 0) : A365092 n = ∑ p ∈ n.primeFactors, (A365092 p + A365092 (n.factorization p)) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · rw [show n = 1 by omega, Nat.primeFactors_one, Finset.sum_empty, f_le_one le_rfl]
  · by_cases hp : n.Prime
    · rw [hp.primeFactors, Finset.sum_singleton, hp.factorization_self, f_le_one le_rfl, add_zero]
    · conv_lhs => rw [A365092]
      split_ifs <;> first | omega | exact absurd ‹Nat.Prime n› hp | exact absurd (show Nat.Prime n by rw [‹n = 2›]; exact Nat.prime_two) hp | exact Finset.sum_attach n.primeFactors (fun q => A365092 q + A365092 (n.factorization q))

lemma f_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hc : Nat.Coprime m n) : A365092 (m * n) = A365092 m + A365092 n := by
  rw [f_sum (m * n) (mul_ne_zero hm hn), hc.primeFactors_mul, Finset.sum_union hc.disjoint_primeFactors, f_sum m hm, f_sum n hn]
  congr 1 <;> refine Finset.sum_congr rfl fun p hp => ?_
  · have hnd : ¬ p ∣ n := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.1 (hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · have hmd : ¬ p ∣ m := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.1 (hc.symm.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hmd, zero_add]

lemma f_pow (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) : A365092 (p ^ e) = A365092 p + A365092 e := by
  rw [f_sum (p ^ e) (pow_ne_zero e hp.ne_zero), Nat.primeFactors_prime_pow he hp, Finset.sum_singleton, hp.factorization_pow, Finsupp.single_eq_same]

lemma f_G : ∀ k, 2 ≤ k → A365092 (G k) = k := fun k => by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk; have h2 := f_two; have h3 : A365092 3 = 3 := by rw [f_prime Nat.prime_three (by norm_num)]; have : 3 - 1 = 2 := rfl; rw [this, h2]
    rcases Nat.lt_or_ge k 7 with h7 | h7
    · interval_cases k
      · exact h2
      · exact h3
      · change A365092 (2 ^ 2) = 4; rw [f_pow 2 2 Nat.prime_two (by norm_num)]; omega
      · change A365092 (3 ^ 2) = 5; rw [f_pow 3 2 Nat.prime_three (by norm_num)]; omega
      · change A365092 (3 ^ 3) = 6; rw [f_pow 3 3 Nat.prime_three (by norm_num)]; omega
    · rw [G_rec k h7, f_pow 2 (G (k - 2)) Nat.prime_two (by have := G_ge (k - 2); omega), ih (k - 2) (by omega) (by omega)]; omega

lemma f_bound : ∀ n, 2 ≤ n → n ≤ G (A365092 n) := fun n => by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hp : n.Prime
    · by_cases h2 : n = 2
      · subst h2; rw [f_two]; decide
      · rw [f_prime hp h2]; have := ih (n - 1) (by omega) (by have := hp.two_le; omega); have := G_succ (A365092 (n - 1)); omega
    · have hn0 : n ≠ 0 := by omega
      set p := n.minFac; have hpp : p.Prime := Nat.minFac_prime (by omega)
      set e := n.factorization p; have he : 1 ≤ e := hpp.factorization_pos_of_dvd hn0 (Nat.minFac_dvd n)
      have hen : e < n := Nat.factorization_lt p hn0
      set m := n / p ^ e; have hsplit : p ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hcop : Nat.Coprime (p ^ e) m := Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hpp hn0)
      have hpe2 : 2 ≤ p ^ e := hpp.two_le.trans (by simpa using Nat.pow_le_pow_right hpp.pos he)
      rcases Nat.lt_or_ge m 2 with hm | hm
      · have hm0 : m ≠ 0 := fun h0 => by rw [h0, mul_zero] at hsplit; omega
        have hm1 : m = 1 := le_antisymm (Nat.lt_succ_iff.1 hm) (Nat.pos_of_ne_zero hm0)
        rw [hm1, mul_one] at hsplit
        have he2 : 2 ≤ e := by by_contra hc; rw [show e = 1 by omega, pow_one] at hsplit; grind
        rw [← hsplit, f_pow p e hpp (by omega)]
        have h1 := ih p (by grind only [Nat.not_prime_iff_minFac_lt]) hpp.two_le
        have h2 := ih e hen he2
        exact ((Nat.pow_le_pow_left h1 e).trans (Nat.pow_le_pow_right (by have := hpp.two_le; omega) h2)).trans
          (G_pow _ _ (G_two_le (hpp.two_le.trans h1)) (G_two_le (he2.trans h2)))
      · have h1 := ih (p ^ e) (by rw [← hsplit]; nlinarith) hpe2
        have h2 := ih m (by rw [← hsplit]; nlinarith) hm
        rw [← hsplit, f_mul (by omega) (by omega) hcop]
        have ha := G_two_le (hpe2.trans h1); have hb := G_two_le (hm.trans h2)
        exact (Nat.mul_le_mul h1 h2).trans ((natMulLePow _ _ (ha.trans (G_ge _)) ((by omega : 1 ≤ _).trans (G_ge _))).trans (G_pow _ _ ha hb))

end OMA.P_a365092

open OMA.P_a365092 in
theorem OMA.solution : type_of% @OMA.S_oeis_a365092.main := fun k hk => by
  rw [A001144_eq k (by omega)]
  refine ⟨⟨(by omega : 1 ≤ k).trans (G_ge k), f_G k hk⟩, fun n ⟨hn1, hnk⟩ => ?_⟩
  rcases Nat.lt_or_ge n 2 with h | h
  · have := f_le_one (show n ≤ 1 by omega); omega
  · exact hnk ▸ f_bound n h

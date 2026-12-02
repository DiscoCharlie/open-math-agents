import OMAStatements.S_mo_182231
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Group.ULift
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.P_mo_182231
open scoped MonoidAlgebra
open MonoidAlgebra

def rel : FreeGroup Bool := FreeGroup.of true * FreeGroup.of false * (FreeGroup.of true)⁻¹ * ((FreeGroup.of false) ^ 6)⁻¹
abbrev BS := PresentedGroup ({rel} : Set (FreeGroup Bool))
def a : BS := PresentedGroup.of false
def t : BS := PresentedGroup.of true

lemma bs_rel : t * a * t⁻¹ = a ^ 6 := by
  have h : PresentedGroup.mk {rel} rel = 1 := PresentedGroup.one_of_mem (Set.mem_singleton rel)
  unfold rel at h; rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow] at h; exact eq_of_mul_inv_eq_one h

def bsLift {K : Type*} [Group K] (x y : K) (h : y * x * y⁻¹ = x ^ 6) : BS →* K :=
  PresentedGroup.toGroup (f := fun b : Bool => if b then y else x) fun r hr => by
    obtain rfl := Set.mem_singleton_iff.1 hr; simp [rel, h]

@[simp] lemma bsLift_a {K : Type*} [Group K] (x y : K) (h) : bsLift x y h a = x := by
  change PresentedGroup.toGroup _ (PresentedGroup.of false) = _; rw [PresentedGroup.toGroup.of]; rfl
@[simp] lemma bsLift_t {K : Type*} [Group K] (x y : K) (h) : bsLift x y h t = y := by
  change PresentedGroup.toGroup _ (PresentedGroup.of true) = _; rw [PresentedGroup.toGroup.of]; rfl

lemma bs_nf (g : BS) : ∃ (i : ℕ) (m : ℤ) (j : ℕ), g = (t ^ i)⁻¹ * a ^ m * t ^ j := by
  have hconj (i : ℕ) : MulAut.conj (t ^ i) a = a ^ (6 ^ i) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', map_mul, MulAut.mul_apply, ih, map_pow, show MulAut.conj t a = a ^ 6 from bs_rel, ← pow_mul, pow_succ']
  have hmove (i : ℕ) (m : ℤ) : t ^ i * a ^ m = a ^ ((6 : ℤ) ^ i * m) * t ^ i := by
    apply mul_inv_eq_iff_eq_mul.1; change MulAut.conj (t ^ i) (a ^ m) = _
    rw [map_zpow, hconj, ← zpow_natCast, ← zpow_mul]; norm_cast
  let S : Subgroup BS :=
    { carrier := {g | ∃ (i : ℕ) (m : ℤ) (j : ℕ), g = (t ^ i)⁻¹ * a ^ m * t ^ j}
      one_mem' := ⟨0, 0, 0, by simp⟩
      inv_mem' := by rintro _ ⟨i, m, j, rfl⟩; exact ⟨j, -m, i, by simp [mul_inv_rev, mul_assoc]⟩
      mul_mem' := by
        rintro _ _ ⟨i, m, j, rfl⟩ ⟨k, n, q, rfl⟩
        rcases le_total j k with h | h
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
          have ha : a ^ m * (t ^ d)⁻¹ = (t ^ d)⁻¹ * a ^ ((6 : ℤ) ^ d * m) :=
            eq_inv_mul_iff_mul_eq.2 (by rw [← mul_assoc, hmove]; simp)
          refine ⟨d + i, (6 : ℤ) ^ d * m + n, q, ?_⟩
          calc _ = (t ^ i)⁻¹ * (a ^ m * (t ^ d)⁻¹) * a ^ n * t ^ q := by rw [pow_add, ((Commute.refl t).pow_pow j d).eq]; group
            _ = _ := by rw [ha, pow_add, zpow_add]; group
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
          refine ⟨i, m + (6 : ℤ) ^ d * n, d + q, ?_⟩
          calc _ = (t ^ i)⁻¹ * a ^ m * (t ^ d * a ^ n) * t ^ q := by rw [pow_add, ((Commute.refl t).pow_pow k d).eq]; group
            _ = _ := by rw [hmove, pow_add, zpow_add]; group }
  exact PresentedGroup.generated_by {rel} S (fun | false => ⟨0, 1, 0, by change a = _; simp⟩ | true => ⟨0, 0, 1, by change t = _; simp⟩) g

def shiftHom (R : Type*) [AddCommGroup R] : Multiplicative R →* Equiv.Perm R where
  toFun r := Equiv.addRight r.toAdd
  map_one' := by ext w; simp
  map_mul' r s := by ext w; change w + (r.toAdd + s.toAdd) = (w + s.toAdd) + r.toAdd; ac_rfl

lemma shift_pow {R : Type*} [CommRing R] (m : ℤ) : (shiftHom R (Multiplicative.ofAdd 1)) ^ m = shiftHom R (Multiplicative.ofAdd (m : R)) := by
  rw [← map_zpow]; congr 1; change m • (1 : R) = (m : R); simp

def bsAff {R : Type*} [CommRing R] (u : Rˣ) (hu : (u : R) = 6) : BS →* Equiv.Perm R :=
  bsLift (shiftHom R (Multiplicative.ofAdd 1))
    ⟨fun r => (u : R) * r, fun r => (↑u⁻¹ : R) * r, fun _ => by simp [← mul_assoc], fun _ => by simp [← mul_assoc]⟩
    (by
      apply mul_inv_eq_iff_eq_mul.2; rw [← zpow_natCast, shift_pow]; ext w
      simp only [Equiv.Perm.mul_apply]; change (u : R) * (w + 1) = (u : R) * w + (((6 : ℕ) : ℤ) : R); simp [mul_add, hu])

lemma bsAff_a {R : Type*} [CommRing R] (u : Rˣ) (hu : (u : R) = 6) (m : ℤ) (x : R) : bsAff u hu (a ^ m) x = x + (m : R) := by
  rw [map_zpow, bsAff, bsLift_a, shift_pow]; rfl

lemma bs_rf : Group.ResiduallyFinite BS := Group.residuallyFinite_of_forall_exists_finite_monoidHom fun g hg => by
  have zne {k : ℤ} {n : ℕ} (hk : k ≠ 0) (hn : k.natAbs < n) : (k : ZMod n) ≠ 0 := fun hz =>
    (not_le_of_gt hn) (Nat.le_of_dvd (Int.natAbs_pos.2 hk) (by simpa using Int.natAbs_dvd_natAbs.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)))
  obtain ⟨i, m, j, rfl⟩ := bs_nf g
  by_cases hij : i = j
  · subst j; have hm : m ≠ 0 := fun h => hg (by simp [h])
    let n := 6 * m.natAbs + 1; have : NeZero n := ⟨by dsimp [n]; omega⟩
    have hc : (6 : ℕ).Coprime n := (Nat.coprime_mul_left_add_right 6 1 m.natAbs).2 (Nat.coprime_one_right 6)
    let f := bsAff (ZMod.unitOfCoprime 6 hc) (ZMod.coe_unitOfCoprime 6 hc)
    refine ⟨Equiv.Perm (ZMod n), inferInstance, inferInstance, f, fun he => ?_⟩
    simp only [map_mul, map_inv, map_pow] at he
    have hh : f (a ^ m) = 1 := by
      calc _ = f t ^ i * (((f t ^ i)⁻¹ * f (a ^ m)) * f t ^ i) * (f t ^ i)⁻¹ := by group
        _ = 1 := by rw [he]; simp
    have hz := congrArg (fun p : Equiv.Perm (ZMod n) => p 0) hh
    rw [show f (a ^ m) 0 = 0 + (m : ZMod n) from bsAff_a _ _ m 0, zero_add] at hz; exact zne hm (by dsimp [n]; omega) hz
  · let k : ℤ := (j : ℤ) - i; let n := k.natAbs + 1; have : NeZero n := ⟨by dsimp [n]; omega⟩
    refine ⟨Multiplicative (ZMod n), inferInstance, inferInstance, bsLift 1 (Multiplicative.ofAdd (1 : ZMod n)) (by simp), fun he => ?_⟩
    have h0 : (k : ZMod n) = 0 := by
      simpa [k, sub_eq_add_neg, add_comm] using congrArg Multiplicative.toAdd
        (by simpa using he : (Multiplicative.ofAdd (1 : ZMod n) ^ i)⁻¹ * Multiplicative.ofAdd (1 : ZMod n) ^ j = 1)
    exact zne (by dsimp [k]; omega) (Nat.lt_succ_self _) h0

lemma bs_inf : Function.Injective (fun m : ℤ => a ^ m) := fun m n h => by
  let u : ℚˣ := Units.mk0 6 (by norm_num); have hu : (u : ℚ) = 6 := rfl
  have he : bsAff u hu (a ^ m) 0 = bsAff u hu (a ^ n) 0 := congrArg (fun g : BS => bsAff u hu g 0) h
  rw [bsAff_a, bsAff_a, zero_add, zero_add] at he; exact_mod_cast he

lemma restrict_mul {C G : Type*} [Group C] [Group G] (f : C →* G) (hf : Function.Injective f) (c : C) (b : ℤ[G]) :
    comapDomain f hf (of ℤ G (f c) * b) = of ℤ C c * comapDomain f hf b := by
  ext x; change (comapDomain f hf (single (f c) 1 * b)).coeff x = (single c 1 * comapDomain f hf b).coeff x
  simp [← map_mul, ← map_inv]

set_option maxHeartbeats 800000 in
lemma cyc_not_unit {G : Type*} [Group G] (g : G) (hg : Function.Injective (fun m : ℤ => g ^ m)) :
    ¬ IsUnit ((of ℤ G g) ^ 2 - of ℤ G g + 1) := fun h => by
  obtain ⟨b, hb⟩ := h.exists_right_inv
  let C := Multiplicative ℤ; let f : C →* G := zpowersHom G g; let c : C := Multiplicative.ofAdd 1
  have hfc : f c = g := zpow_one g
  let P : ℤ[G] →+ ℤ[C] := comapDomainAddMonoidHom f hg
  have hPm (d : C) : P (of ℤ G (f d) * b) = of ℤ C d * P b := restrict_mul f hg d b
  have hP1 : P 1 = 1 := by change comapDomain f hg (1 : ℤ[G]) = 1; simpa only [map_one, ← one_def] using comapDomain_single_map (R := ℤ) f hg 1 1
  have hP2 : P ((of ℤ G g) ^ 2 * b) = (of ℤ C c) ^ 2 * P b := by
    have hh := hPm (c ^ (2 : ℕ)); rwa [map_pow f, hfc, map_pow (of ℤ G), map_pow (of ℤ C)] at hh
  have hbc : ((of ℤ C c) ^ 2 - of ℤ C c + 1) * P b = 1 := by
    simpa only [add_mul, sub_mul, one_mul, map_add, map_sub, hP2, show P (of ℤ G g * b) = of ℤ C c * P b by simpa only [hfc] using hPm c, hP1]
      using congrArg P hb
  let u : (ZMod 7)ˣ := ZMod.unitOfCoprime 3 (by decide)
  let ev := MonoidAlgebra.lift ℤ (ZMod 7) C ((Units.coeHom (ZMod 7)).comp (zpowersHom _ u))
  have hev : ev (of ℤ C c) = 3 := by
    change MonoidAlgebra.lift ℤ (ZMod 7) C _ (of ℤ C c) = 3; rw [MonoidAlgebra.lift_of]
    change (↑(u ^ (1 : ℤ)) : ZMod 7) = 3; rw [zpow_one]; exact ZMod.coe_unitOfCoprime 3 (by decide)
  have hc := congrArg ev hbc; rw [map_mul, map_add, map_sub, map_pow, hev, map_one, show (3 : ZMod 7) ^ 2 - 3 + 1 = 0 by decide, zero_mul] at hc
  exact (by decide : (0 : ZMod 7) ≠ 1) hc

open scoped IsMulCommutative in
lemma cyc_pow {R : Type*} [Ring R] (x : R) (k : ℕ) (hx : (x ^ 6) ^ k = x) : IsUnit (x ^ 2 - x + 1) := by
  let A := Algebra.adjoin ℤ ({x} : Set R); let y : A := ⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩
  have hy : (y ^ 6) ^ k = y := Subtype.ext hx
  have hdiv : y ^ 2 - y + 1 ∣ y ^ 6 - 1 := ⟨(y + 1) * (y ^ 3 - 1), by ring⟩
  have hsub : y ^ 2 - y + 1 ∣ y - 1 := by have := hdiv.trans (sub_one_dvd_pow_sub_one (y ^ 6) k); rwa [hy] at this
  have hd : y ^ 2 - y + 1 ∣ 1 := by
    have := dvd_sub (dvd_refl (y ^ 2 - y + 1)) (dvd_mul_of_dvd_right hsub y)
    rwa [show y ^ 2 - y + 1 - y * (y - 1) = 1 by ring] at this
  exact (isUnit_iff_dvd_one.2 hd).map A.val

lemma cyc_unit_fin {G : Type*} [Group G] [Finite G] (g s : G) (h : s * g * s⁻¹ = g ^ 6) : IsUnit ((of ℤ G g) ^ 2 - of ℤ G g + 1) := by
  have hs : SemiconjBy s g (g ^ 6) := mul_inv_eq_iff_eq_mul.1 h
  have he : orderOf (g ^ 6) = orderOf g := (hs.orderOf_eq s).symm
  have hp : 0 < orderOf g := orderOf_pos g
  have hcop : Nat.Coprime (orderOf g) 6 := by
    change Nat.gcd (orderOf g) 6 = 1; by_contra hn
    have hpos := Nat.gcd_pos_of_pos_left 6 hp
    have hlt := Nat.div_lt_self hp (show 1 < Nat.gcd (orderOf g) 6 by omega)
    rw [← orderOf_pow g (n := 6), he] at hlt; exact lt_irrefl _ hlt
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime (x := g) hcop.symm
  exact cyc_pow _ k (by simpa only [map_pow] using congrArg (of ℤ G) hk)

end OMA.P_mo_182231

universe u
open OMA.P_mo_182231 MonoidAlgebra in
lemma OMA.P_mo_182231.bs_refutes : ¬ OMA.S_mo_182231.ResidualUnitDetection.{u} := fun h => by
  unfold OMA.S_mo_182231.ResidualUnitDetection at h
  let e : BS ≃* ULift.{u} BS := MulEquiv.ulift.symm
  have : Group.IsFinitelyPresented (ULift.{u} BS) := Group.IsFinitelyPresented.equiv e
  have : Group.ResiduallyFinite BS := bs_rf
  have : Group.ResiduallyFinite (ULift.{u} BS) := Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup.2 fun g hg =>
    e.symm.injective (by rw [map_one]; exact Group.eq_one_iff_forall_finiteIndexNormalSubroup _ fun H => hg (H.comap e.symm.toMonoidHom))
  let a' := e a
  have ha : Function.Injective (fun m : ℤ => a' ^ m) := fun m n hmn => bs_inf (e.injective (by simpa only [a', map_zpow] using hmn))
  have : Infinite (ULift.{u} BS) := Infinite.of_injective _ ha
  let x := of ℤ (ULift.{u} BS) a'
  refine cyc_not_unit a' ha (h (ULift.{u} BS) (x ^ 2 - x + 1) fun H => ?_)
  let q := QuotientGroup.mk' H.toSubgroup; let f := q.comp e.toMonoidHom
  have hq : q (e t) * q a' * (q (e t))⁻¹ = q a' ^ 6 := by
    change f t * f a * (f t)⁻¹ = f a ^ 6; simpa only [map_mul, map_inv, map_pow] using congrArg f bs_rel
  let F := mapDomainAlgHom ℤ ℤ q; change IsUnit (F (x ^ 2 - x + 1))
  rw [map_add, map_sub, map_pow, show F x = of ℤ _ (q a') from mapDomain_single, map_one]
  exact cyc_unit_fin (q a') (q (e t)) hq

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182231.main) := OMA.P_mo_182231.bs_refutes

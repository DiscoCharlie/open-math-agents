import OMAStatements.S_mo_307777
import Mathlib

namespace OMA.P_mo_307777
open TensorProduct

abbrev F := ZMod 2
abbrev V := ZMod 2 × ZMod 2
abbrev D := DualNumber F
abbrev Mt := Matrix (Fin 2) (Fin 2) (Polynomial F)

noncomputable def Lam : SymmetricPower F (Fin 2) F →+ F :=
  AddCon.lift _ (PiTensorProduct.constantBaseRingEquiv (Fin 2) F).toLinearMap.toAddMonoidHom (AddCon.addConGen_le.2 fun _ _ h => by
    cases h with
    | perm e f =>
      show (PiTensorProduct.constantBaseRingEquiv (Fin 2) F) _ = (PiTensorProduct.constantBaseRingEquiv (Fin 2) F) _
      rw [PiTensorProduct.constantBaseRingEquiv_tprod, PiTensorProduct.constantBaseRingEquiv_tprod]; exact (Equiv.prod_comp e f).symm)

lemma add_r {M N : Type} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (m : MultilinearMap F (fun _ : Fin 2 => M) N) (x y y' : M) : m ![x, y + y'] = m ![x, y] + m ![x, y'] := by
  have h := m.map_update_add ![x, y] 1 y y'
  rw [show Function.update ![x, y] 1 (y + y') = ![x, y + y'] by funext i; fin_cases i <;> rfl,
      show Function.update ![x, y] 1 y = ![x, y] by funext i; fin_cases i <;> rfl,
      show Function.update ![x, y] 1 y' = ![x, y'] by funext i; fin_cases i <;> rfl] at h; exact h

lemma hsum_aux : SymmetricPower.tprod F (fun _ : Fin 2 => ((1, 1) : V)) =
    SymmetricPower.tprod F (fun _ : Fin 2 => ((1, 0) : V)) + SymmetricPower.tprod F (fun _ : Fin 2 => ((0, 1) : V)) := by
  set a : V := (1, 0); set b : V := (0, 1)
  have add_l (x x' y : V) : SymmetricPower.tprod F ![x + x', y] = SymmetricPower.tprod F ![x, y] + SymmetricPower.tprod F ![x', y] := by
    have h := (SymmetricPower.tprod F).map_update_add ![x, y] 0 x x'
    rw [show Function.update ![x, y] 0 (x + x') = ![x + x', y] by funext i; fin_cases i <;> rfl,
        show Function.update ![x, y] 0 x = ![x, y] by funext i; fin_cases i <;> rfl,
        show Function.update ![x, y] 0 x' = ![x', y] by funext i; fin_cases i <;> rfl] at h; exact h
  have sw : SymmetricPower.tprod F ![b, a] = SymmetricPower.tprod F ![a, b] := by
    rw [← SymmetricPower.tprod_equiv (R := F) (Equiv.swap (0 : Fin 2) 1) ![a, b]]; congr 1; funext i; fin_cases i <;> rfl
  have two (z : SymmetricPower F (Fin 2) V) : z + z = 0 := by rw [← two_smul F z, show (2 : F) = 0 by decide, zero_smul]
  rw [show ((1, 1) : V) = a + b by simp [a, b], show (fun _ : Fin 2 => a + b) = ![a + b, a + b] by funext i; fin_cases i <;> rfl,
      show (fun _ : Fin 2 => a) = ![a, a] by funext i; fin_cases i <;> rfl, show (fun _ : Fin 2 => b) = ![b, b] by funext i; fin_cases i <;> rfl,
      add_l, add_r, add_r, sw]
  calc SymmetricPower.tprod F ![a, a] + SymmetricPower.tprod F ![a, b] + (SymmetricPower.tprod F ![a, b] + SymmetricPower.tprod F ![b, b])
      = SymmetricPower.tprod F ![a, a] + (SymmetricPower.tprod F ![a, b] + SymmetricPower.tprod F ![a, b]) + SymmetricPower.tprod F ![b, b] := by abel
    _ = _ := by rw [two]; simp

noncomputable def ev {A : Type} [Ring A] [Algebra F A] (u : A) : TensorAlgebra F F →ₐ[F] A :=
  TensorAlgebra.lift F (LinearMap.toSpanSingleton F A u)

lemma ev_nat {A B : Type} [Ring A] [Algebra F A] [Ring B] [Algebra F B] (θ : A →ₐ[F] B) (u : A) (z : TensorAlgebra F F) :
    θ (ev u z) = ev (θ u) z :=
  congrArg (fun f => f z) (TensorAlgebra.hom_ext (LinearMap.ext_ring (by simp [ev])) : θ.comp (ev u) = ev (θ u))

noncomputable def Ψ {A : Type} [Ring A] [Algebra F A] (p q : A) : TensorAlgebra F V →ₐ[F] A :=
  TensorAlgebra.lift F (LinearMap.coprod (LinearMap.toSpanSingleton F A p) (LinearMap.toSpanSingleton F A q))

lemma Ψ_span {A : Type} [Ring A] [Algebra F A] (p q : A) (v : V) (z : TensorAlgebra F F) :
    Ψ p q (TensorAlgebra.lift F (TensorAlgebra.ι F ∘ₗ LinearMap.toSpanSingleton F V v) z) = ev (v.1 • p + v.2 • q) z :=
  congrArg (fun f => f z) (TensorAlgebra.hom_ext (LinearMap.ext_ring (by simp [ev, Ψ])) :
    (Ψ p q).comp (TensorAlgebra.lift F (TensorAlgebra.ι F ∘ₗ LinearMap.toSpanSingleton F V v)) = ev (v.1 • p + v.2 • q))

lemma Ψ_map {A : Type} [Ring A] [Algebra F A] (p q : A) (g : V →ₗ[F] V) (z : TensorAlgebra F V) :
    Ψ p q (TensorAlgebra.lift F (TensorAlgebra.ι F ∘ₗ g) z) =
      Ψ ((g (1, 0)).1 • p + (g (1, 0)).2 • q) ((g (0, 1)).1 • p + (g (0, 1)).2 • q) z :=
  congrArg (fun f => f z) (TensorAlgebra.hom_ext (LinearMap.prod_ext (LinearMap.ext_ring (by simp [Ψ])) (LinearMap.ext_ring (by simp [Ψ]))) :
    (Ψ p q).comp (TensorAlgebra.lift F (TensorAlgebra.ι F ∘ₗ g)) = _)

lemma affine (z : TensorAlgebra F V) :
    (Ψ (DualNumber.eps : D) DualNumber.eps z).fst = (Ψ (DualNumber.eps : D) 0 z).fst ∧
    (Ψ (DualNumber.eps : D) 0 z).fst = (Ψ (0 : D) DualNumber.eps z).fst ∧
    (Ψ (DualNumber.eps : D) DualNumber.eps z).snd = (Ψ (DualNumber.eps : D) 0 z).snd + (Ψ (0 : D) DualNumber.eps z).snd := by
  induction z using TensorAlgebra.induction with
  | algebraMap r => simp [TrivSqZeroExt.algebraMap_eq_inl]
  | ι y => simp [Ψ]
  | mul x y hx hy =>
    obtain ⟨h1, h2, h3⟩ := hx; obtain ⟨k1, k2, k3⟩ := hy
    simp only [map_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    refine ⟨by rw [h1, k1], by rw [h2, k2], by rw [h3, k3, h1, k1, ← h2, ← k2]; ring⟩
  | add x y hx hy =>
    obtain ⟨h1, h2, h3⟩ := hx; obtain ⟨k1, k2, k3⟩ := hy
    simp only [map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]
    exact ⟨by rw [h1, k1], by rw [h2, k2], by rw [h3, k3]; ring⟩

lemma xx (y : Polynomial F) : y + y = 0 := by
  rw [← two_mul, show (2 : Polynomial F) = Polynomial.C (2 : F) from (map_ofNat Polynomial.C 2).symm, show (2 : F) = 0 from rfl, map_zero, zero_mul]

noncomputable def ν : Mt := !![Polynomial.X, Polynomial.X ^ 2; 1, Polynomial.X]
noncomputable def uu : Mt := !![0, Polynomial.X ^ 2; 0, 0]
noncomputable def ww : Mt := !![0, 0; 1, 0]

lemma ν_sq : ν * ν = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ν, Matrix.mul_apply, Fin.sum_univ_two, pow_two, mul_comm, xx]

noncomputable def θ : DualNumber (Polynomial F) →ₐ[F] Mt :=
  DualNumber.lift ⟨(IsScalarTower.toAlgHom F (Polynomial F) Mt, ν), ν_sq, fun a => (Algebra.commutes a ν).symm⟩

noncomputable def sz (u : Mt) (hu : u * u = 0) : D →ₐ[F] Mt :=
  DualNumber.lift ⟨(Algebra.ofId F Mt, u), hu, fun a => (Algebra.commutes a u).symm⟩

end OMA.P_mo_307777

open OMA.P_mo_307777 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307777.main) := fun h => by
  obtain ⟨φ, hinj, hnat⟩ := h F 2
  set t := φ F (SymmetricPower.tprod F (fun _ : Fin 2 => (1 : F))) with ht
  have sq (w : V) : φ V (SymmetricPower.tprod F (fun _ : Fin 2 => w)) = TensorAlgebra.lift F (TensorAlgebra.ι F ∘ₗ LinearMap.toSpanSingleton F V w) t := by
    simpa only [LinearMap.toSpanSingleton_apply, one_smul] using hnat F V (LinearMap.toSpanSingleton F V w) (fun _ => 1)
  have hadd (A : Type) [Ring A] [Algebra F A] (p q : A) : ev (p + q) t = ev p t + ev q t := by
    have e := congrArg (Ψ p q) (congrArg (φ V) hsum_aux)
    rw [map_add, map_add, sq, sq, sq, Ψ_span, Ψ_span, Ψ_span] at e; simpa using e
  set a : V := (1, 0); set b : V := (0, 1); set W := φ V (SymmetricPower.tprod F ![a, b])
  have nat2 (g : V →ₗ[F] V) : φ V (SymmetricPower.tprod F ![g a, g b]) = TensorAlgebra.lift F (TensorAlgebra.ι F ∘ₗ g) W := by
    have := hnat V V g ![a, b]; rwa [show (fun i => g (![a, b] i)) = ![g a, g b] by funext i; fin_cases i <;> rfl] at this
  have hW1 (p : D) : Ψ p 0 W = 0 := by
    have := nat2 (LinearMap.inl F F F ∘ₗ LinearMap.fst F F F)
    have z : SymmetricPower.tprod F ![(LinearMap.inl F F F ∘ₗ LinearMap.fst F F F) a, (LinearMap.inl F F F ∘ₗ LinearMap.fst F F F) b] = 0 := by
      rw [show (LinearMap.inl F F F ∘ₗ LinearMap.fst F F F) b = 0 by simp [b]]; exact (SymmetricPower.tprod F).map_coord_zero (1 : Fin 2) (by simp)
    rw [z, map_zero] at this; have e := congrArg (Ψ p 0) this; rw [map_zero, Ψ_map] at e; simpa [a, b] using e.symm
  have hW2 (q : D) : Ψ 0 q W = 0 := by
    have := nat2 (LinearMap.inr F F F ∘ₗ LinearMap.snd F F F)
    have z : SymmetricPower.tprod F ![(LinearMap.inr F F F ∘ₗ LinearMap.snd F F F) a, (LinearMap.inr F F F ∘ₗ LinearMap.snd F F F) b] = 0 := by
      rw [show (LinearMap.inr F F F ∘ₗ LinearMap.snd F F F) a = 0 by simp [a]]; exact (SymmetricPower.tprod F).map_coord_zero (0 : Fin 2) (by simp)
    rw [z, map_zero] at this; have e := congrArg (Ψ 0 q) this; rw [map_zero, Ψ_map] at e; simpa [a, b] using e.symm
  have hW3 : Ψ (DualNumber.eps : D) DualNumber.eps W = 0 := by
    obtain ⟨h1, _, h3⟩ := affine W; rw [hW1, hW2] at h3; rw [hW1] at h1
    exact TrivSqZeroExt.ext (by simpa using h1) (by simpa using h3)
  have hev : ev (DualNumber.eps : D) t = 0 := by
    let g : V →ₗ[F] V := LinearMap.id + LinearMap.inl F F F ∘ₗ LinearMap.snd F F F
    have := nat2 g
    rw [show g a = a by simp [g, a], show g b = a + b by simp [g, a, b], add_r, map_add,
      show (![a, a] : Fin 2 → V) = fun _ => a by funext i; fin_cases i <;> rfl, sq] at this
    have e := congrArg (Ψ (DualNumber.eps : D) 0) this
    rw [map_add, Ψ_span, Ψ_map, hW1, show g (1, 0) = (1, 0) by simp [g], show g (0, 1) = (1, 1) by simp [g]] at e
    simp only [one_smul, zero_smul, add_zero, a] at e; rwa [hW3] at e
  have hsz (u : Mt) (hu : u * u = 0) : ev u t = 0 := by
    have := ev_nat (sz u hu) DualNumber.eps t; rw [hev, map_zero] at this; simpa [sz] using this.symm
  have hθv : θ (DualNumber.eps + TrivSqZeroExt.inl Polynomial.X) = uu + ww := by
    rw [map_add]; simp only [θ, DualNumber.lift_apply_eps, DualNumber.lift_apply_inl]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ν, uu, ww, Matrix.algebraMap_matrix_apply, xx]
  have hθ : θ (ev (DualNumber.eps + TrivSqZeroExt.inl Polynomial.X) t) = 0 := by
    rw [ev_nat, hθv, hadd, hsz uu (by ext i j; fin_cases i <;> fin_cases j <;> simp [uu, Matrix.mul_apply, Fin.sum_univ_two]),
      hsz ww (by ext i j; fin_cases i <;> fin_cases j <;> simp [ww, Matrix.mul_apply, Fin.sum_univ_two]), add_zero]
  have e0 : ev (DualNumber.eps + TrivSqZeroExt.inl Polynomial.X : DualNumber (Polynomial F)) t = 0 := by
    set e := ev (DualNumber.eps + TrivSqZeroExt.inl Polynomial.X : DualNumber (Polynomial F)) t
    have h10 := congrFun (congrFun hθ 1) 0; have h00 := congrFun (congrFun hθ 0) 0
    change (algebraMap (Polynomial F) Mt e.fst + algebraMap (Polynomial F) Mt e.snd * ν) 1 0 = 0 at h10
    change (algebraMap (Polynomial F) Mt e.fst + algebraMap (Polynomial F) Mt e.snd * ν) 0 0 = 0 at h00
    simp [ν, Matrix.algebraMap_matrix_apply, Matrix.mul_apply] at h10 h00
    rw [h10] at h00; simp at h00; exact TrivSqZeroExt.ext (by simpa using h00) (by simpa using h10)
  have hX : ev (Polynomial.X : Polynomial F) t = 0 := by
    have := ev_nat (TrivSqZeroExt.fstHom F (Polynomial F) (Polynomial F)) (DualNumber.eps + TrivSqZeroExt.inl Polynomial.X : DualNumber (Polynomial F)) t
    rw [e0, map_zero] at this; simpa using this.symm
  have ht' : t = 0 := by
    have h1 : (Polynomial.aeval (TensorAlgebra.ι F (1 : F))).comp (ev (Polynomial.X : Polynomial F)) = AlgHom.id F _ :=
      TensorAlgebra.hom_ext (LinearMap.ext_ring (by simp [ev]))
    have h2 := congrArg (fun φ => φ t) h1; simp only [AlgHom.comp_apply, hX, map_zero, AlgHom.id_apply] at h2; exact h2.symm
  have hs : SymmetricPower.tprod F (fun _ : Fin 2 => (1 : F)) = 0 := hinj F (by rw [← ht, ht', map_zero])
  have hL : Lam (SymmetricPower.tprod F (fun _ : Fin 2 => (1 : F))) = 1 := by
    show (PiTensorProduct.constantBaseRingEquiv (Fin 2) F) (PiTensorProduct.tprod F _) = 1
    rw [PiTensorProduct.constantBaseRingEquiv_tprod]; simp
  rw [hs, map_zero] at hL; exact (by decide : (0 : F) ≠ 1) hL

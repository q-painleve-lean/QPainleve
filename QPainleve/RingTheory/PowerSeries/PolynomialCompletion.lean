/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.PowerSeries.Trunc
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.RingTheory.PowerSeries.Expansion
import QPainleve.Algebra.Module.Projective.CompHom
import QPainleve.RingTheory.AdicCompletion.Span
import TauCeti.RingTheory.PowerSeries.Jacobson
import TauCeti.RingTheory.AdicCompletion.Regular.Reduction
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.TensorProduct.Projective

/-! # Completing polynomial modules at the variable -/

public noncomputable section

open scoped TensorProduct PowerSeries
open AdicCompletion

namespace Polynomial

variable (R : Type*) [CommRing R]

local notation "I" => Ideal.span (singleton (X : R[X]) : Set R[X])

/-- The parameter completion of a polynomial ring as an algebra over the
polynomial ring itself. -/
def adicCompletionEquivPowerSeries : AdicCompletion I R[X] ≃ₐ[R[X]] R⟦X⟧ := by
  let ε := aeval (R := R) (0 : R)
  have he : RingHom.ker (ε : R[X] →+* R) = I := by
    rw [← ker_constantCoeff]
    congr 1
    exact RingHom.ext fun p ↦ (coeff_zero_eq_aeval_zero p).symm
  let e := ε.completionEquivOfKer he isRegular_X.left
  refine AlgEquiv.ofCommutes e.toRingEquiv fun p ↦ ?_
  change ε.completionEquivOfKer he _ (of I _ p) = _
  rw [AlgHom.completionEquivOfKer_of, ← aeval_X_left_apply p, AlgHom.expansionOfKer_aeval,
    aeval_X_left_apply]
  rfl

@[simp] theorem adicCompletionEquivPowerSeries_of (p : R[X]) :
    adicCompletionEquivPowerSeries R (of I _ p) = (p : R⟦X⟧) := by
  exact (adicCompletionEquivPowerSeries R).commutes p

@[simp] theorem adicCompletionEquivPowerSeries_symm_coe (p : R[X]) :
    (adicCompletionEquivPowerSeries R).symm (p : R⟦X⟧) = of I _ p :=
  (adicCompletionEquivPowerSeries R).symm_apply_eq.mpr
    (adicCompletionEquivPowerSeries_of R p).symm

@[simp] theorem adicCompletionEquivPowerSeries_symm_X :
    (adicCompletionEquivPowerSeries R).symm PowerSeries.X = of I _ X := by
  simpa only [coe_X] using adicCompletionEquivPowerSeries_symm_coe R X

/-- The order-`n` residue of a formal power series is represented by its truncation. -/
theorem eval_adicCompletionEquivPowerSeries_symm (n : ℕ) (p : R⟦X⟧) :
    AdicCompletion.eval I R[X] n ((adicCompletionEquivPowerSeries R).symm p) =
      Submodule.Quotient.mk (PowerSeries.trunc n p) := by
  obtain ⟨q, hq⟩ := PowerSeries.X_pow_dvd_sub_trunc n p
  rw [← Submodule.mkQ_apply, ← eval_of, ← adicCompletionEquivPowerSeries_symm_coe,
    ← sub_eq_zero, ← map_sub, ← map_sub, hq, map_mul, map_pow,
    adicCompletionEquivPowerSeries_symm_X, ← LinearMap.mem_ker]
  apply pow_smul_top_le_ker_eval
  change algebraMap R[X] (AdicCompletion I R[X]) X ^ n *
    (adicCompletionEquivPowerSeries R).symm q ∈ _
  rw [← map_pow, ← Algebra.smul_def]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self X) n)
    Submodule.mem_top

@[simp] theorem val_adicCompletionEquivPowerSeries_symm (n : ℕ) (p : R⟦X⟧) :
    ((adicCompletionEquivPowerSeries R).symm p).val n =
      Submodule.Quotient.mk (PowerSeries.trunc n p) :=
  eval_adicCompletionEquivPowerSeries_symm R n p

@[simp↓] theorem mk_trunc_adicCompletionEquivPowerSeries (n : ℕ) (x : AdicCompletion I R[X]) :
    Submodule.Quotient.mk (PowerSeries.trunc n (adicCompletionEquivPowerSeries R x)) =
      x.val n := by
  rw [← val_adicCompletionEquivPowerSeries_symm, AlgEquiv.symm_apply_apply]

variable (M : Type*) [AddCommGroup M] [Module R[X] M]

local notation "e" => AlgEquiv.symm (adicCompletionEquivPowerSeries R)

/-- Power series act on the completion via the inverse polynomial completion
isomorphism. -/
@[instance_reducible] def powerSeriesModuleAdicCompletion : Module R⟦X⟧ (AdicCompletion I M) :=
  Module.compHom _ (e).toRingEquiv.toRingHom

local notation "act" => powerSeriesModuleAdicCompletion R M

theorem powerSeriesModuleAdicCompletion_smul (p : R⟦X⟧) (x : AdicCompletion I M) :
    letI := act
    p • x = e p • x := by rfl

theorem isScalarTower_powerSeriesModuleAdicCompletion :
    letI := act
    IsScalarTower R[X] R⟦X⟧ (AdicCompletion I M) := by
  let := act
  apply IsScalarTower.of_algebraMap_smul
  intro p x
  rw [powerSeriesModuleAdicCompletion_smul, AlgEquiv.commutes, algebraMap_smul]

/-- Completed polynomial maps restrict to linear maps over power series. -/
theorem compatibleSMul_powerSeriesModuleAdicCompletion (N : Type*) [AddCommGroup N]
    [Module R[X] N] :
    letI := act
    letI := powerSeriesModuleAdicCompletion R N
    LinearMap.CompatibleSMul (AdicCompletion I M) (AdicCompletion I N) R⟦X⟧
      (AdicCompletion I R[X]) := by
  let := act
  let := powerSeriesModuleAdicCompletion R N
  exact LinearMap.CompatibleSMul.of_compHom (σ := (e).toRingEquiv.toRingHom)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Transport finite projectivity of a completed module to the power series ring. -/
theorem finite_projective_powerSeriesModuleAdicCompletion
    [Module.Finite (AdicCompletion I R[X]) (AdicCompletion I M)]
    [Module.Projective (AdicCompletion I R[X]) (AdicCompletion I M)] :
    letI := act
    Module.Finite R⟦X⟧ (AdicCompletion I M) ∧ Module.Projective R⟦X⟧ (AdicCompletion I M) :=
  Module.finite_projective_compHom (e).toRingEquiv (AdicCompletion I M)

/-- Transport the tensor comparison to the power series ring. -/
theorem isBaseChange_powerSeries_of (hb : Function.Bijective (ofTensorProduct I M)) :
    letI := act
    letI := isScalarTower_powerSeriesModuleAdicCompletion R M
    IsBaseChange R⟦X⟧ (of I M) := by
  let := act
  have := isScalarTower_powerSeriesModuleAdicCompletion R M
  let a := TensorProduct.congr (e).toLinearEquiv (LinearEquiv.refl R[X] M)
  have he : ((of I M).liftBaseChange R⟦X⟧).restrictScalars R[X] =
      ((ofTensorProduct I M).restrictScalars R[X]).comp a.toLinearMap := by
    apply TensorProduct.ext'
    intro p x
    rw [LinearMap.restrictScalars_apply, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, ofTensorProduct_tmul, powerSeriesModuleAdicCompletion_smul]
    rfl
  apply IsBaseChange.iff_liftBaseChange_bijective.mpr
  rw [← LinearMap.coe_restrictScalars R[X], he]
  exact hb.comp a.bijective

/-- A family of polynomial maps that splits a completed module into
factors also computes scalar extension when the source completion does. -/
theorem isBaseChange_powerSeries_pi_of_bijective
    (hb : letI := act
          letI := isScalarTower_powerSeriesModuleAdicCompletion R M
          IsBaseChange R⟦X⟧ (of I M))
    {ι : Type*} {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module R[X] (N i)] (f : ∀ i, M →ₗ[R[X]] N i)
    (h : Function.Bijective (LinearMap.pi fun i ↦ AdicCompletion.map I (f i))) :
    letI := fun i ↦ powerSeriesModuleAdicCompletion R (N i)
    letI := fun i ↦ isScalarTower_powerSeriesModuleAdicCompletion R (N i)
    IsBaseChange R⟦X⟧ (LinearMap.pi fun i ↦ (of I _).comp (f i)) := by
  let := act
  have := isScalarTower_powerSeriesModuleAdicCompletion R M
  let := fun i ↦ powerSeriesModuleAdicCompletion R (N i)
  have := fun i ↦ isScalarTower_powerSeriesModuleAdicCompletion R (N i)
  have := fun i ↦ compatibleSMul_powerSeriesModuleAdicCompletion R M (N i)
  let g := LinearEquiv.ofBijective (LinearMap.pi fun i ↦
    (AdicCompletion.map I (f i)).restrictScalars R⟦X⟧) h
  refine IsBaseChange.of_equiv (hb.equiv.trans g) fun x ↦ ?_
  funext i
  rw [LinearEquiv.trans_apply, IsBaseChange.equiv_tmul, one_smul]
  exact map_of I (f i) x

end Polynomial

namespace Polynomial

open scoped Pointwise
open Submodule

attribute [local instance] powerSeriesModuleAdicCompletion
  isScalarTower_powerSeriesModuleAdicCompletion

/-- Original sections generate the completion as soon as the completion
itself is finite. -/
theorem span_range_adicCompletionOf_eq_top_of_finite (R U : Type*) [CommRing R]
    [AddCommGroup U] [Module R[X] U]
    [Module.Finite R⟦X⟧ (AdicCompletion (Ideal.span {(X : R[X])}) U)] :
    span R⟦X⟧ (Set.range (of (Ideal.span {(X : R[X])}) U)) = ⊤ := by
  apply span_range_of_eq_top_of_le_jacobson _ U (fg_span_singleton _)
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
    show algebraMap R[X] R⟦X⟧ (X : R[X]) = PowerSeries.X from coe_X]
  simp [PowerSeries.mem_jacobson_iff]

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R[X] M]
    [Module R M] [IsScalarTower R R[X] M]

local notation "z" => (X : R[X])
local notation "I" => Ideal.span (singleton z : Set R[X])
local notation "Q" => QuotSMulTop z M

/-- A section of reduction modulo the variable lifts to an isomorphism
on completions whenever the variable acts injectively. -/
theorem bijective_map_liftBaseChange_of_section (hz : IsSMulRegular M z)
    (s : Q →ₗ[R] M) (hs : ∀ q, Submodule.Quotient.mk (p := z • ⊤) (s q) = q) :
    Function.Bijective (AdicCompletion.map I (s.liftBaseChange R[X])) := by
  apply hz.bijective_adicCompletion_map
  let j : Q →ₗ[R] QuotSMulTop z (R[X] ⊗[R] Q) :=
    ((z • (⊤ : Submodule R[X] (R[X] ⊗[R] Q))).mkQ.restrictScalars R).comp
      (TensorProduct.mk R R[X] Q 1)
  have hj : Function.Surjective j := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    induction y using TensorProduct.inductionOn with
    | add a b ha hb =>
      obtain ⟨u, hu⟩ := ha
      obtain ⟨v, hv⟩ := hb
      exact ⟨u + v, by rw [map_add, hu, hv, Submodule.Quotient.mk_add]⟩
    | tmul p q =>
      refine ⟨p.coeff 0 • q, ?_⟩
      rw [map_smul]
      have hp : p ⊗ₜ[R] q = p • ((1 : R[X]) ⊗ₜ[R] q) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hp, Submodule.Quotient.mk_smul]
      change _ = p • (j q)
      conv_rhs => lhs; rw [← X_mul_divX_add p]
      rw [add_smul, mul_smul, Module.mem_annihilator.mp
        (QuotSMulTop.mem_annihilator (R[X] ⊗[R] Q) z) _, zero_add, ← algebraMap_eq, algebraMap_smul]
  have hi : Function.LeftInverse (QuotSMulTop.map z (s.liftBaseChange R[X])) j := by
    intro q
    change QuotSMulTop.map z _ (Submodule.Quotient.mk (1 ⊗ₜ[R] q)) = q
    rw [QuotSMulTop.map_apply_mk, LinearMap.liftBaseChange_tmul, one_smul, hs]
  exact ⟨(hi.rightInverse_of_surjective hj).injective, hi.surjective⟩

/-- Finiteness of the special fiber suffices for finiteness of the completion
of a polynomial module over power series. -/
theorem finite_powerSeriesModuleAdicCompletion_of_quotSMulTop [Module.Finite R Q] :
    letI := powerSeriesModuleAdicCompletion R M
    Module.Finite R⟦X⟧ (AdicCompletion I M) := by
  let := powerSeriesModuleAdicCompletion R M
  have hI : (I).FG := fg_span_singleton z
  let S := AdicCompletion I R[X]
  let J : Ideal S := (I).map (algebraMap R[X] S)
  have : IsAdicComplete J S :=
    (IsAdicComplete.map_algebraMap_iff I S).mpr (AdicCompletion.isAdicComplete hI)
  have : IsAdicComplete J (AdicCompletion I M) :=
    (IsAdicComplete.map_algebraMap_iff I (AdicCompletion I M)).mpr
      (AdicCompletion.isAdicComplete hI)
  let N : Submodule S (AdicCompletion I M) := J • ⊤
  have hker : LinearMap.ker (N.mkQ.restrictScalars R[X]) =
      LinearMap.ker (AdicCompletion.eval I M 1) := by
    rw [LinearMap.ker_restrictScalars, Submodule.ker_mkQ,
      ← AdicCompletion.pow_smul_top_eq_ker_eval hI, pow_one, ideal_span_singleton_smul]
    ext x
    simp [N, J, Ideal.map_span, ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists, algebraMap_smul]
  let e1 : (AdicCompletion I M ⧸ N) ≃ₗ[R[X]] M ⧸ (I ^ 1 • (⊤ : Submodule R[X] M)) :=
    ((N.mkQ.restrictScalars R[X]).quotKerEquivOfSurjective
      (Submodule.mkQ_surjective _)).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker).trans
        ((AdicCompletion.eval I M 1).quotKerEquivOfSurjective
          (AdicCompletion.eval_surjective I M 1)))
  let e2 : (M ⧸ (I ^ 1 • (⊤ : Submodule R[X] M))) ≃ₗ[R[X]] Q :=
    Submodule.quotEquivOfEq _ _ (by rw [pow_one, ideal_span_singleton_smul])
  have : Module.Finite R[X] Q := Module.Finite.of_restrictScalars_finite R R[X] Q
  have : Module.Finite R[X] (AdicCompletion I M ⧸ N) :=
    Module.Finite.equiv (e1.trans e2).symm
  have : Module.Finite S (AdicCompletion I M ⧸ N) :=
    Module.Finite.of_restrictScalars_finite R[X] S _
  have : Module.Finite S (AdicCompletion I M) :=
    Module.Finite.of_finite_quotient_smul_top J (AdicCompletion I M)
  exact Module.Finite.compHom_of_surjective
    (adicCompletionEquivPowerSeries R).symm.toRingEquiv.toRingHom
    (adicCompletionEquivPowerSeries R).symm.surjective

private def subquotientEquivQuotSMulTop (N : Submodule R[X] M) :
    N.Subquotient (z • N) ≃ₗ[R] QuotSMulTop z ↥N :=
  (quotEquivOfEq _ _ (by
    rw [← map_lsmul_eq_smul, TauCeti.comap_subtype_map_lsmul,
      TauCeti.range_lsmul_eq_smul_top])).restrictScalars R

/-- A completed polynomial submodule is finite over power series once its
first quotient is finite over the coefficients. -/
theorem finite_powerSeriesModuleAdicCompletion_of_subquotient
    (N : Submodule R[X] M) [Module.Finite R (N.Subquotient (z • N))] :
    letI := powerSeriesModuleAdicCompletion R ↥N
    Module.Finite R⟦X⟧ (AdicCompletion I ↥N) := by
  have := Module.Finite.equiv (subquotientEquivQuotSMulTop R M N)
  exact finite_powerSeriesModuleAdicCompletion_of_quotSMulTop R _

/-- Finite projectivity of the special fiber suffices for the completion
of a polynomial module without variable torsion. -/
theorem finite_projective_powerSeriesModuleAdicCompletion_of_quotSMulTop
    (hz : IsSMulRegular M z) [Module.Finite R Q] [Module.Projective R Q] :
    letI := powerSeriesModuleAdicCompletion R M
    Module.Finite R⟦X⟧ (AdicCompletion I M) ∧ Module.Projective R⟦X⟧ (AdicCompletion I M) := by
  let f := (z • (⊤ : Submodule R[X] M)).mkQ.restrictScalars R
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _))
  let a := (LinearEquiv.ofBijective _ (ofTensorProduct_bijective_of_finite_projective I
    (R[X] ⊗[R] Q))).trans (LinearEquiv.ofBijective _
      (bijective_map_liftBaseChange_of_section R M hz s (LinearMap.congr_fun hs)))
  have := Module.Finite.equiv a
  have := Module.Projective.of_equiv a
  exact finite_projective_powerSeriesModuleAdicCompletion R M

/-- A completed polynomial submodule is finite projective as soon as the variable
acts injectively on it and its first quotient is finite projective. -/
theorem finite_projective_powerSeriesModuleAdicCompletion_of_subquotient
    (N : Submodule R[X] M)
    (hreg : IsSMulRegular N z)
    [Module.Finite R (N.Subquotient (z • N))]
    [Module.Projective R (N.Subquotient (z • N))] :
    letI := powerSeriesModuleAdicCompletion R ↥N
    Module.Finite R⟦X⟧ (AdicCompletion I ↥N) ∧
      Module.Projective R⟦X⟧ (AdicCompletion I ↥N) := by
  have := Module.Finite.equiv (subquotientEquivQuotSMulTop R M N)
  have := Module.Projective.of_equiv (subquotientEquivQuotSMulTop R M N)
  exact finite_projective_powerSeriesModuleAdicCompletion_of_quotSMulTop R _ hreg

end Polynomial

/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.RingTheory.PowerSeries.Trunc
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.RingTheory.PowerSeries.Expansion
import QPainleve.Algebra.Module.Projective.CompHom
import TauCeti.RingTheory.AdicCompletion.Finite

/-! # Completing polynomial modules at the variable

With `open scoped Polynomial`, `simp` uses `AdicCompletion.eval_apply` before simplifying
the quotient type. This lets polynomial representatives simplify before truncation.
-/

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

-- Normalize evaluation before the polynomial quotient simplifies to an ideal quotient.
attribute [scoped simp↓] AdicCompletion.eval_apply

@[simp] theorem val_adicCompletionEquivPowerSeries_symm (n : ℕ) (p : R⟦X⟧) :
    ((adicCompletionEquivPowerSeries R).symm p).val n =
      Submodule.Quotient.mk (PowerSeries.trunc n p) :=
  eval_adicCompletionEquivPowerSeries_symm R n p

@[simp↓] theorem mk_trunc_adicCompletionEquivPowerSeries (n : ℕ) (x : AdicCompletion I R[X]) :
    Submodule.Quotient.mk (PowerSeries.trunc n (adicCompletionEquivPowerSeries R x)) =
      AdicCompletion.eval I R[X] n x := by
  rw [← eval_adicCompletionEquivPowerSeries_symm, AlgEquiv.symm_apply_apply]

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

/-- Transport finite projectivity of a completed module to the power series ring. -/
theorem finite_projective_powerSeriesModuleAdicCompletion
    [Module.Finite (AdicCompletion I R[X]) (AdicCompletion I M)]
    [Module.Projective (AdicCompletion I R[X]) (AdicCompletion I M)] :
    letI := act
    Module.Finite R⟦X⟧ (AdicCompletion I M) ∧ Module.Projective R⟦X⟧ (AdicCompletion I M) :=
  Module.finite_projective_compHom (e).toRingEquiv (AdicCompletion I M)

/-- For finite projective polynomial modules the canonical map to the
completion is extension of scalars to power series, over any base ring. -/
theorem isBaseChange_powerSeries_of [Module.Finite R[X] M] [Module.Projective R[X] M] :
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
  exact (ofTensorProduct_bijective_of_finite_projective I M).comp a.bijective

/-- A family of polynomial maps that splits a completed module into
factors also computes scalar extension to power series. Only the source
has to be finite projective. -/
theorem isBaseChange_powerSeries_pi_of_bijective [Module.Finite R[X] M]
    [Module.Projective R[X] M] {ι : Type*} {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module R[X] (N i)] (f : ∀ i, M →ₗ[R[X]] N i)
    (h : Function.Bijective (LinearMap.pi fun i ↦ AdicCompletion.map I (f i))) :
    letI := fun i ↦ powerSeriesModuleAdicCompletion R (N i)
    letI := fun i ↦ isScalarTower_powerSeriesModuleAdicCompletion R (N i)
    IsBaseChange R⟦X⟧ (LinearMap.pi fun i ↦ (of I _).comp (f i)) := by
  let := act
  have := isScalarTower_powerSeriesModuleAdicCompletion R M
  let := fun i ↦ powerSeriesModuleAdicCompletion R (N i)
  have := fun i ↦ isScalarTower_powerSeriesModuleAdicCompletion R (N i)
  let A := AdicCompletion I R[X]
  let W := ∀ i, AdicCompletion I (N i)
  have : LinearMap.CompatibleSMul (AdicCompletion I M) W R⟦X⟧ A :=
    LinearMap.CompatibleSMul.of_compHom (σ := (e).toRingEquiv.toRingHom)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let g := LinearEquiv.ofBijective (LinearMap.pi fun i ↦ AdicCompletion.map I (f i)) h
  refine IsBaseChange.of_equiv ((isBaseChange_powerSeries_of R M).equiv.trans
    (g.restrictScalars R⟦X⟧)) fun x ↦ ?_
  ext i
  simp only [LinearEquiv.trans_apply, IsBaseChange.equiv_tmul, one_smul,
    LinearEquiv.restrictScalars_apply, g, LinearEquiv.ofBijective_apply, LinearMap.pi_apply,
    map_of, LinearMap.comp_apply]

end Polynomial

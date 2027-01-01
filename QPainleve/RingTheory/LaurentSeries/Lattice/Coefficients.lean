/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.Algebra.Module.LinearMap.CompHom
public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.HahnSeries.Map
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower

/-! # Comparison of projective lattices under Laurent coefficient maps -/

public noncomputable section

open scoped PowerSeries LaurentSeries TensorProduct

variable {R S U V : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup U] [Module R⟦X⟧ U] [Module R⸨X⸩ U] [IsScalarTower R⟦X⟧ R⸨X⸩ U]
    [AddCommGroup V] [Module S⟦X⟧ V] [Module S⸨X⸩ V] [IsScalarTower S⟦X⟧ S⸨X⸩ V]
local notation "τ" => HahnSeries.mapRingHom (Γ := ℤ) (algebraMap R S)

namespace LinearMap

/-- View the extension of a power series submodule inside the new
punctured module. The map is defined without requiring injectivity. -/
def liftLaurentCoefficients (f : U →ₛₗ[τ] V) (P : Submodule R⟦X⟧ U) :
    S⟦X⟧ ⊗[R⟦X⟧] P →ₗ[S⟦X⟧] V := by
  let := Module.compHom V (algebraMap R⟦X⟧ S⟦X⟧)
  have := IsScalarTower.of_compHom R⟦X⟧ S⟦X⟧ V
  have h (a : R⟦X⟧) :
      τ (algebraMap R⟦X⟧ R⸨X⸩ a) = algebraMap S⟦X⟧ S⸨X⸩ (algebraMap R⟦X⟧ S⟦X⟧ a) :=
    DFunLike.congr_fun (TauCeti.LaurentSeries.mapRingHom_comp_algebraMap (algebraMap R S)) a
  let g := (f.restrictScalarsₛₗ h).toLinearMapOfCompHom (fun _ _ ↦ rfl)
  exact (g.comp P.subtype).liftBaseChange S⟦X⟧

@[simp] theorem liftLaurentCoefficients_tmul (f : U →ₛₗ[τ] V) (P : Submodule R⟦X⟧ U)
    (a : S⟦X⟧) (x : P) :
    f.liftLaurentCoefficients P (a ⊗ₜ[R⟦X⟧] x) = a • f x := by
  simp only [liftLaurentCoefficients, liftBaseChange_tmul, comp_apply, coe_toLinearMapOfCompHom,
    restrictScalarsₛₗ_apply, Submodule.subtype_apply]

end LinearMap

namespace TauCeti.ProjectiveLattice

attribute [local instance] HahnSeries.coefficientAlgebra

local instance : IsScalarTower R⟦X⟧ R⸨X⸩ S⸨X⸩ :=
  .of_algebraMap_eq fun a ↦
    (DFunLike.congr_fun (LaurentSeries.mapRingHom_comp_algebraMap (algebraMap R S)) a).symm

local instance : IsLocalization (Algebra.algebraMapSubmonoid S⟦X⟧
    (Submonoid.powers (PowerSeries.X : R⟦X⟧))) S⸨X⸩ := by
  rw [Algebra.algebraMapSubmonoid_powers, PowerSeries.algebraMap_X]
  exact LaurentSeries.of_powerSeries_localization

local notation "T" => Submonoid.powers (PowerSeries.X : R⟦X⟧)

variable (L : ProjectiveLattice R⟦X⟧ R⸨X⸩ U)
    {f : U →ₛₗ[(HahnSeries.mapRingHom (Γ := ℤ) (algebraMap R S))] V}
    (hf : letI := Module.compHom V (HahnSeries.mapRingHom (Γ := ℤ) (algebraMap R S))
          letI := IsScalarTower.of_compHom R⸨X⸩ S⸨X⸩ V
          IsBaseChange S⸨X⸩ (f.toLinearMapOfCompHom fun _ _ ↦ rfl))
    {Q : Submodule S⟦X⟧ V}
    (he : Submodule.span S⟦X⟧ (f '' L) = Q)

/-- A projective lattice expanding to a prescribed target span identifies
the tensor product over power series with that span. -/
def coefficientEquiv : S⟦X⟧ ⊗[R⟦X⟧] L.toSubmodule ≃ₗ[S⟦X⟧] Q :=
  letI := Module.compHom V (HahnSeries.mapRingHom (Γ := ℤ) (algebraMap R S))
  letI := Module.compHom V (algebraMap R⟦X⟧ S⸨X⸩)
  letI := IsScalarTower.of_compHom R⸨X⸩ S⸨X⸩ V
  letI := IsScalarTower.of_compHom R⟦X⟧ S⸨X⸩ V
  letI := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ V
  letI := IsScalarTower.to₁₂₄ R⟦X⟧ S⟦X⟧ S⸨X⸩ V
  (L.baseChangeEquiv S⟦X⟧ T hf).trans
    (LinearEquiv.ofEq _ _ ((L.toSubmodule_baseChange T hf).trans (by
      rw [LinearMap.coe_toLinearMapOfCompHom]
      exact he)))

private theorem coefficientEquiv_tmul (a : S⟦X⟧) (x : L.toSubmodule) :
    (L.coefficientEquiv hf he (a ⊗ₜ[R⟦X⟧] x) : V) = a • f x := by
  simp only [coefficientEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    baseChangeEquiv_tmul, LinearMap.coe_toLinearMapOfCompHom]

@[simp] theorem coe_coefficientEquiv_apply (x : S⟦X⟧ ⊗[R⟦X⟧] L.toSubmodule) :
    (L.coefficientEquiv hf he x : V) = f.liftLaurentCoefficients L.toSubmodule x := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => rw [coefficientEquiv_tmul, LinearMap.liftLaurentCoefficients_tmul]
  | add x y hx hy => rw [map_add, Submodule.coe_add, hx, hy, map_add]

@[simp] theorem liftLaurentCoefficients_coefficientEquiv_symm (x : Q) :
    f.liftLaurentCoefficients L.toSubmodule ((L.coefficientEquiv hf he).symm x) = x := by
  rw [← L.coe_coefficientEquiv_apply hf he, LinearEquiv.apply_symm_apply]

end TauCeti.ProjectiveLattice

/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.LaurentBaseChange
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Chart
public import QPainleve.RingTheory.LaurentSeries.Polynomial.Coefficients
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.CoordinateChange
import QPainleve.RingTheory.TensorProduct.CommSq
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

/-! # Pullback on Laurent expansions at either end of the projective line -/

public noncomputable section

open scoped PowerSeries LaurentSeries TensorProduct
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules LaurentPolynomial

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]

local notation "D(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "U(" A ")" => D(A, 0) ⊓ D(A, 1)
local notation "B(" M ")" => Functor.obj (pullback (baseChangeProjection R S)) M
local notation "σ" => AddMonoidAlgebra.mapRingHom ℤ (algebraMap R S)
local notation "τ" => HahnSeries.mapRingHom (Γ := ℤ) (algebraMap R S)

attribute [local instance] Scheme.algebraOfOver

variable (M : (projectiveLine R).Modules) (i : Fin 2)

/-- Pullback of torus sections, semilinear in either Laurent coordinate. -/
def baseChangeTorusSectionsAt :
    letI := laurentModuleAt R M i
    letI := laurentModuleAt S B(M) i
    Γ(M, U(R)) →ₛₗ[σ] Γ(B(M), U(S)) := by
  let := laurentModuleAt R M i
  let := laurentModuleAt S B(M) i
  refine { (baseChangeTorusSections S M).toAddMonoidHom with map_smul' := ?_ }
  intro p x
  change baseChangeTorusSections S M (p • x) = σ p • baseChangeTorusSections S M x
  rw [laurentModuleAt_smul, laurentModuleAt_smul, baseChangeTorusSections_apply,
    baseChangeTorusSections_apply, map_smulₛₗ,
    baseChangeProjection_appLE_torusCoordinateAlgEquiv]

@[simp] theorem baseChangeTorusSectionsAt_apply (x : Γ(M, U(R))) :
    baseChangeTorusSectionsAt S M i x = baseChangeTorusSections S M x := by rfl

private theorem map_inclusion (p : R[T;T⁻¹]) :
    τ (algebraMap R[T;T⁻¹] R⸨X⸩ p) = algebraMap S[T;T⁻¹] S⸨X⸩ (σ p) := by
  rw [algebraMap_eq_toLaurentSeries, algebraMap_eq_toLaurentSeries, mapRingHom_toLaurentSeries]

/-- Pullback of Laurent expansions by changing the coefficients of series
and pulling back the section in each pure tensor. -/
def baseChangeTorusExpansion :
    torusExpansionModule R M i →ₛₗ[τ] torusExpansionModule S B(M) i := by
  let := laurentModuleAt R M i
  let := laurentModuleAt S B(M) i
  exact (baseChangeTorusSectionsAt S M i).baseChangeₛₗ (map_inclusion S)

@[simp] theorem baseChangeTorusExpansion_tmul (a : R⸨X⸩) (x : Γ(M, U(R))) :
    letI := laurentModuleAt R M i
    letI := laurentModuleAt S B(M) i
    baseChangeTorusExpansion S M i (a ⊗ₜ[R[T;T⁻¹]] x) =
      τ a ⊗ₜ[S[T;T⁻¹]] baseChangeTorusSections S M x := by
  let := laurentModuleAt R M i
  let := laurentModuleAt S B(M) i
  exact LinearMap.baseChangeₛₗ_tmul (baseChangeTorusSectionsAt S M i) (map_inclusion S) a x

@[simp] theorem baseChangeTorusExpansion_torusExpansion (x : Γ(M, U(R))) :
    baseChangeTorusExpansion S M i (torusExpansion R M i x) =
      torusExpansion S B(M) i (baseChangeTorusSections S M x) := by
  let := laurentModuleAt R M i
  let := laurentModuleAt S B(M) i
  rw [torusExpansion_apply, torusExpansion_apply, baseChangeTorusExpansion_tmul, map_one]

open scoped AlgebraMonoidAlgebra

/-- On quasicoherent modules, torus sections extend over the Laurent
polynomial rings in the chosen coordinate. -/
theorem isBaseChange_baseChangeTorusSectionsAt [M.IsQuasicoherent] :
    letI := laurentModuleAt R M i
    letI := laurentModuleAt S B(M) i
    letI := Module.compHom Γ(B(M), U(S)) σ
    letI := IsScalarTower.of_compHom R[T;T⁻¹] S[T;T⁻¹] Γ(B(M), U(S))
    IsBaseChange S[T;T⁻¹] ((baseChangeTorusSectionsAt S M i).toLinearMapOfCompHom
      fun _ _ ↦ rfl) := by
  let := laurentModuleAt R M i
  let := laurentModuleAt S B(M) i
  let := sectionsBaseModule R M U(R)
  let := sectionsBaseModule S B(M) U(S)
  let := Module.compHom Γ(B(M), U(S)) (algebraMap R S)
  let := Module.compHom Γ(B(M), U(S)) σ
  have := isScalarTower_laurentModule R M i
  have := isScalarTower_laurentModule S B(M) i
  have := IsScalarTower.of_compHom R S Γ(B(M), U(S))
  have := IsScalarTower.of_compHom R[T;T⁻¹] S[T;T⁻¹] Γ(B(M), U(S))
  have := IsScalarTower.to₁₃₄ R S S[T;T⁻¹] Γ(B(M), U(S))
  have := IsScalarTower.to₁₂₄ R R[T;T⁻¹] S[T;T⁻¹] Γ(B(M), U(S))
  refine IsBaseChange.of_restrictScalars (R := R) (R' := S)
    (TensorProduct.isBaseChange _ _ _).restrictScalars_of_isPushout ?_
  convert isBaseChange_baseChangeTorusSections S M using 1
  ext x
  rw [LinearMap.restrictScalars_apply, LinearMap.coe_toLinearMapOfCompHom,
    baseChangeTorusSectionsAt_apply]

attribute [local instance] HahnSeries.coefficientAlgebra

/-- For a quasicoherent sheaf, passage to the punctured disc of the
pullback is scalar extension along the coefficient map on Laurent series.
No flatness of the coefficient map is required. -/
theorem isBaseChange_baseChangeTorusExpansion [M.IsQuasicoherent] :
    letI := Module.compHom (torusExpansionModule S B(M) i) τ
    letI := IsScalarTower.of_compHom R⸨X⸩ S⸨X⸩ (torusExpansionModule S B(M) i)
    IsBaseChange S⸨X⸩ ((baseChangeTorusExpansion S M i).toLinearMapOfCompHom
      fun _ _ ↦ rfl) := by
  let := laurentModuleAt R M i
  let := laurentModuleAt S B(M) i
  let := Module.compHom Γ(B(M), U(S)) σ
  have := IsScalarTower.of_compHom R[T;T⁻¹] S[T;T⁻¹] Γ(B(M), U(S))
  let := Module.compHom (torusExpansionModule S B(M) i) τ
  have := IsScalarTower.of_compHom R⸨X⸩ S⸨X⸩ (torusExpansionModule S B(M) i)
  refine (isBaseChange_baseChangeTorusSectionsAt S M i).of_commSq
    (isBaseChange_torusExpansion R M i) (isBaseChange_torusExpansion S B(M) i)
    (map_inclusion S) ?_
  intro x
  rw [LinearMap.coe_toLinearMapOfCompHom, LinearMap.coe_toLinearMapOfCompHom,
    baseChangeTorusSectionsAt_apply, baseChangeTorusExpansion_torusExpansion]

end TauCeti.AlgebraicGeometry.projectiveLine

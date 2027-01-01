/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.CoordinateChange
public import TauCeti.AlgebraicGeometry.VectorBundle.GenericFiber.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import QPainleve.Algebra.Module.LocalizedModule.Span

/-!
# The generic fiber in Laurent coordinates

The projective-line function field is the fraction field of Laurent polynomials
via the coordinate at zero. For glued lattices the original Laurent module
localizes to the actual generic fiber by restriction to the generic point.
Use `open scoped TorusAtZero` to select this coordinate.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules
open scoped nonZeroDivisors

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (K : Type u) [CommRing K] [IsDomain K]

local notation "P" => projectiveLine K
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord K i)
local notation "U" => D(0) ⊓ D(1)
local notation "F" => Scheme.functionField P
local notation "V(" E ")" => ModuleCat.carrier (ObjectProperty.FullSubcategory.obj
  (Functor.obj (FiniteLocallyFreeSheaf.genericFiber P) E))
local notation "e" => torusCoordinateAlgEquiv K 0
local notation "aff" => IsAffineOpen.inf (isAffineOpen_basicOpen_coord K 0)
  (isAffineOpen_basicOpen_coord K 1)

attribute [local instance] Scheme.algebraOfOver

namespace TorusAtZero

/-- The Laurent coordinate at zero as a rational function. -/
scoped instance functionFieldAlgebra : Algebra K[T;T⁻¹] F :=
  (((P).germToFunctionField U).hom.comp (e).toRingEquiv.toRingHom).toAlgebra

theorem algebraMap_functionField_apply (p : K[T;T⁻¹]) :
    algebraMap K[T;T⁻¹] F p = ((P).germToFunctionField U).hom (e p) := by rfl

/-- The pullback of a Laurent function along the geometric shift is rescaling. -/
theorem qShift_functionFieldMap_algebraMap (q : Kˣ) (p : K[T;T⁻¹]) :
    (qShift K q).hom.functionFieldMap (algebraMap K[T;T⁻¹] F p) =
      algebraMap K[T;T⁻¹] F (rescale K q p) := by
  rw [algebraMap_functionField_apply, algebraMap_functionField_apply,
    ← qShift_appLE_torusCoordinateAlgEquiv_zero]
  exact (ConcreteCategory.congr_hom ((qShift K q).hom.appLE_germToFunctionField U U
    (qShift_preimage_inf_basicOpen_coord K q).ge) (e p)).symm

scoped instance isFractionRing_functionField : IsFractionRing K[T;T⁻¹] F := by
  have := functionField_isFractionRing_of_isAffineOpen P U aff
  exact IsFractionRing.of_ringEquiv_left (e).toRingEquiv (fun _ ↦ rfl)

/-- Laurent scalars on the generic fiber in the same coordinate. -/
scoped instance genericFiberModule (E : FiniteLocallyFreeSheaf (projectiveLine K)) :
    Module K[T;T⁻¹] V(E) := Module.compHom _ (algebraMap K[T;T⁻¹] F)

scoped instance genericFiberTower (E : FiniteLocallyFreeSheaf (projectiveLine K)) :
    IsScalarTower K[T;T⁻¹] F V(E) := IsScalarTower.of_compHom _ _ _

end TorusAtZero

open scoped TorusAtZero

variable (E : FiniteLocallyFreeSheaf (projectiveLine K))

/-- Restriction to the generic point as a Laurent-linear map. -/
def torusSectionsToGenericFiber : Γ(E.obj, U) →ₗ[K[T;T⁻¹]] V(E) where
  toFun := E.sectionsToGenericFiber U
  map_add' := map_add _
  map_smul' p z := by
    rw [laurentModuleAt_smul K E.obj 0, map_smulₛₗ]
    rfl

@[simp] theorem torusSectionsToGenericFiber_apply (z : Γ(E.obj, U)) :
    torusSectionsToGenericFiber K E z = E.sectionsToGenericFiber U z := by rfl

instance isLocalizedModule_torusSectionsToGenericFiber :
    IsLocalizedModule K[T;T⁻¹]⁰ (torusSectionsToGenericFiber K E) :=
  (LinearMap.isLocalizedModule_iff_span_range_eq_top (A := F) K[T;T⁻¹]⁰
    (torusSectionsToGenericFiber K E) (E.sectionsToGenericFiber_injective U)).mpr
      (E.span_range_sectionsToGenericFiber_eq_top U aff)

namespace PolynomialLattices

variable {K} {M : Type u} [AddCommGroup M] [Module K[T;T⁻¹] M]
    (L : PolynomialLattices K M)

/-- Restrict the given Laurent module to the generic fiber of its glued bundle. -/
def toGenericFiber : M →ₗ[K[T;T⁻¹]] V(L.bundle) :=
  (torusSectionsToGenericFiber K L.bundle).comp L.gluedLaurentEquiv.symm.toLinearMap

theorem toGenericFiber_apply (m : M) :
    L.toGenericFiber m = L.bundle.sectionsToGenericFiber U (L.gluedLaurentEquiv.symm m) := by rfl

@[simp] theorem toGenericFiber_gluedLaurentEquiv (z : Γ(L.bundle.obj, U)) :
    L.toGenericFiber (L.gluedLaurentEquiv z) = L.bundle.sectionsToGenericFiber U z := by
  rw [toGenericFiber_apply, LinearEquiv.symm_apply_apply]

theorem injective_toGenericFiber : Function.Injective L.toGenericFiber :=
  (L.bundle.sectionsToGenericFiber_injective U).comp L.gluedLaurentEquiv.symm.injective

instance isLocalizedModule_toGenericFiber : IsLocalizedModule K[T;T⁻¹]⁰ L.toGenericFiber :=
  (IsLocalizedModule.comp_iff_of_bijective_right K[T;T⁻¹]⁰ L.gluedLaurentEquiv.symm.toLinearMap
    L.gluedLaurentEquiv.symm.bijective).mpr
      (isLocalizedModule_torusSectionsToGenericFiber K L.bundle)

end PolynomialLattices

end TauCeti.AlgebraicGeometry.projectiveLine

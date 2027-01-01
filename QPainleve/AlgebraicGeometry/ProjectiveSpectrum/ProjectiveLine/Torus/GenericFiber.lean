/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Basic
public import QPainleve.AlgebraicGeometry.VectorBundle.GenericFiber.AffineChart
public import QPainleve.AlgebraicGeometry.Morphisms.OpenImmersion.Image
import all QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Coordinates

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
local notation "j" => torusChart K 0

attribute [local instance] Scheme.algebraOfOver

namespace TorusAtZero

/-- The Laurent coordinate at zero as a rational function. -/
scoped instance functionFieldAlgebra : Algebra K[T;T⁻¹] F :=
  (j).chartToFunctionField.toAlgebra

/-- The pullback of a Laurent function along the geometric shift is rescaling. -/
@[simp] theorem qShift_functionFieldMap_algebraMap (q : Kˣ) (p : K[T;T⁻¹]) :
    (qShift K q).hom.functionFieldMap (algebraMap K[T;T⁻¹] F p) =
      algebraMap K[T;T⁻¹] F (rescale K q p) :=
  (j).functionFieldMap_chartToFunctionField j _ (torusChart_zero_comp_qShift K q) p

scoped instance isFractionRing_functionField : IsFractionRing K[T;T⁻¹] F :=
  (j).isFractionRing_chartToFunctionField

/-- Laurent scalars on the generic fiber in the same coordinate. -/
scoped instance genericFiberModule (E : FiniteLocallyFreeSheaf (projectiveLine K)) :
    Module K[T;T⁻¹] V(E) := Module.compHom _ (algebraMap K[T;T⁻¹] F)

scoped instance genericFiberTower (E : FiniteLocallyFreeSheaf (projectiveLine K)) :
    IsScalarTower K[T;T⁻¹] F V(E) := IsScalarTower.of_compHom _ _ _

-- Transport the affine chart and its section modules to the overlap used for gluing.
private theorem chart_on_overlap (W : (P).Opens) [Nonempty W] (h : j ''ᵁ ⊤ = W) :
    let a := (j).chartAlgEquivOfEq (torusChart_over K 0) h
    (∀ p, algebraMap K[T;T⁻¹] F p = ((P).germToFunctionField W).hom (a p)) ∧
      ∀ (E : FiniteLocallyFreeSheaf P) [Module K[T;T⁻¹] Γ(E.obj, W)],
        (∀ (p : K[T;T⁻¹]) (x : Γ(E.obj, W)), p • x = a p • x) →
        ∃ f : Γ(E.obj, W) →ₗ[K[T;T⁻¹]] V(E),
          (∀ x, f x = E.sectionsToGenericFiber W x) ∧ IsLocalizedModule K[T;T⁻¹]⁰ f := by
  subst W
  have he : ((j).chartAlgEquivOfEq (torusChart_over K 0) rfl).toRingEquiv =
      (j).chartRingEquiv := RingEquiv.ext fun p ↦ (j).chartAlgEquivOfEq_rfl _ p
  refine ⟨fun p ↦ ?_, fun E m hm ↦ ?_⟩
  · rw [Scheme.Hom.chartAlgEquivOfEq_rfl]
    exact (j).chartToFunctionField_apply p
  · have hm' : m = Module.compHom Γ(E.obj, j ''ᵁ ⊤) (j).chartRingEquiv.toRingHom := by
      rw [← he]
      exact Module.ext' _ _ hm
    subst m
    exact ⟨E.chartSectionsToGenericFiber j, E.chartSectionsToGenericFiber_apply j,
      E.isLocalizedModule_chartSectionsToGenericFiber j⟩

theorem algebraMap_functionField_apply (p : K[T;T⁻¹]) :
    algebraMap K[T;T⁻¹] F p = ((P).germToFunctionField U).hom (e p) :=
  (chart_on_overlap K U (image_torusChart_top K 0)).1 p

end TorusAtZero

open scoped TorusAtZero

variable (E : FiniteLocallyFreeSheaf (projectiveLine K))

local notation "H" => And.right (TorusAtZero.chart_on_overlap K U (image_torusChart_top K 0))
  E (laurentModuleAt_smul K (ObjectProperty.FullSubcategory.obj E) 0)

/-- Restriction to the generic point as a Laurent-linear map. -/
def torusSectionsToGenericFiber : Γ(E.obj, U) →ₗ[K[T;T⁻¹]] V(E) := (H).choose

@[simp] theorem torusSectionsToGenericFiber_apply (z : Γ(E.obj, U)) :
    torusSectionsToGenericFiber K E z = E.sectionsToGenericFiber U z := (H).choose_spec.1 z

instance isLocalizedModule_torusSectionsToGenericFiber :
    IsLocalizedModule K[T;T⁻¹]⁰ (torusSectionsToGenericFiber K E) := (H).choose_spec.2

namespace PolynomialLattices

variable {K} {M : Type u} [AddCommGroup M] [Module K[T;T⁻¹] M]
    (L : PolynomialLattices K M)

/-- Restrict the given Laurent module to the generic fiber of its glued bundle. -/
def toGenericFiber : M →ₗ[K[T;T⁻¹]] V(L.bundle) :=
  (torusSectionsToGenericFiber K L.bundle).comp L.gluedLaurentEquiv.symm.toLinearMap

theorem toGenericFiber_apply (m : M) :
    L.toGenericFiber m = L.bundle.sectionsToGenericFiber U (L.gluedLaurentEquiv.symm m) := by
  rw [toGenericFiber, LinearMap.comp_apply, torusSectionsToGenericFiber_apply]
  rfl

@[simp] theorem toGenericFiber_gluedLaurentEquiv (z : Γ(L.bundle.obj, U)) :
    L.toGenericFiber (L.gluedLaurentEquiv z) = L.bundle.sectionsToGenericFiber U z := by
  rw [toGenericFiber_apply, LinearEquiv.symm_apply_apply]

theorem injective_toGenericFiber : Function.Injective L.toGenericFiber := by
  simp only [Function.Injective, toGenericFiber_apply]
  exact (L.bundle.sectionsToGenericFiber_injective U).comp L.gluedLaurentEquiv.symm.injective

instance isLocalizedModule_toGenericFiber : IsLocalizedModule K[T;T⁻¹]⁰ L.toGenericFiber :=
  (IsLocalizedModule.comp_iff_of_bijective_right K[T;T⁻¹]⁰ L.gluedLaurentEquiv.symm.toLinearMap
    L.gluedLaurentEquiv.symm.bijective).mpr
      (isLocalizedModule_torusSectionsToGenericFiber K L.bundle)

end PolynomialLattices

end TauCeti.AlgebraicGeometry.projectiveLine

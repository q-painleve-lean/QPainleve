/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.SectionMap
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.BaseChange
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Sections
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.CoordinateChange
import QPainleve.AlgebraicGeometry.Modules.Restriction.Pullback
import QPainleve.AlgebraicGeometry.Modules.Pullback.Preimage
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.HomExt

/-!
# Laurent sections under a change of base

The restriction image from either chart is generated over the new
coefficient ring by the pullback of its original image. No flatness
or local freeness is needed.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules LaurentPolynomial

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]

local notation "D(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "U(" A ")" => D(A, 0) ⊓ D(A, 1)
local notation "π" => baseChangeProjection R S
local notation "e" => baseChangeProjection_preimage_inf_basicOpen_coord (R := R) S
local notation "B(" M ")" => Functor.obj (pullback π) M

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

variable (M : (projectiveLine R).Modules)

/-- Pullback of Laurent sections as a map over the original coefficient ring. -/
def baseChangeTorusSections :
    letI := sectionsBaseModule R M U(R)
    letI := sectionsBaseModule S B(M) U(S)
    letI := Module.compHom Γ(B(M), U(S)) (algebraMap R S)
    Γ(M, U(R)) →ₗ[R] Γ(B(M), U(S)) :=
  (π).pullbackSectionsBaseLinearOfEq M (isPullback_baseChangeProjection R S).toCommSq e

theorem baseChangeTorusSections_apply (x : Γ(M, U(R))) :
    baseChangeTorusSections S M x = (π).pullbackSectionsLE M U(R) U(S) (e).ge x :=
  (π).pullbackSectionsBaseLinearOfEq_apply M (isPullback_baseChangeProjection R S).toCommSq e x

/-- Scalar extension acts coefficientwise on Laurent polynomials. -/
theorem baseChangeTorusSections_smul (p : R[T;T⁻¹]) (x : Γ(M, U(R))) :
    baseChangeTorusSections S M (p • x) =
      AddMonoidAlgebra.mapRingHom ℤ (algebraMap R S) p • baseChangeTorusSections S M x := by
  rw [baseChangeTorusSections_apply, laurentModuleAt_smul R _ 0, map_smulₛₗ,
    laurentModuleAt_smul S _ 0,
    baseChangeTorusSections_apply]
  exact congrArg (· • (π).pullbackSectionsLE M U(R) U(S) (e).ge x)
    (baseChangeProjection_appLE_torusCoordinateAlgEquiv R S 0 p)

variable {M} {N : (projectiveLine R).Modules}

/-- The comparison is natural on all modules. -/
@[simp] theorem baseChangeTorusSections_naturality (f : M ⟶ N) (x : Γ(M, U(R))) :
    ((pullback π).map f).app U(S) (baseChangeTorusSections S M x) =
      baseChangeTorusSections S N (f.app U(R) x) := by
  rw [baseChangeTorusSections_apply, baseChangeTorusSections_apply,
    Scheme.Hom.pullbackSectionsLE_naturality]

section

variable [M.IsQuasicoherent]

local notation "aff(" A ")" => IsAffineOpen.inf
  (isAffineOpen_basicOpen_coord A 0) (isAffineOpen_basicOpen_coord A 1)
local notation "bc" => Scheme.Hom.pullbackSectionsHom π aff(R) aff(S) (Eq.ge e)
local notation "bce" => Scheme.Hom.pullbackSectionsLinearEquiv π aff(R) aff(S) (Eq.ge e)

@[simp] theorem pullbackSectionsHom_baseChangeTorusSections
    (f : Γ(M, U(R)) →ₗ[Γ(projectiveLine R, U(R))] Γ(N, U(R))) (x : Γ(M, U(R))) :
    bc f (baseChangeTorusSections S M x) = baseChangeTorusSections S N (f x) := by
  rw [baseChangeTorusSections_apply, Scheme.Hom.pullbackSectionsHom_apply,
    baseChangeTorusSections_apply]

@[simp] theorem pullbackSectionsLinearEquiv_baseChangeTorusSections [N.IsQuasicoherent]
    (a : Γ(M, U(R)) ≃ₗ[Γ(projectiveLine R, U(R))] Γ(N, U(R))) (x : Γ(M, U(R))) :
    bce a (baseChangeTorusSections S M x) = baseChangeTorusSections S N (a x) := by
  rw [baseChangeTorusSections_apply, Scheme.Hom.pullbackSectionsLinearEquiv_apply,
    baseChangeTorusSections_apply]

end

variable (M) [M.IsQuasicoherent]

/-- Pullback of Laurent sections exhibits scalar extension over the base ring. -/
theorem isBaseChange_baseChangeTorusSections :
    letI := sectionsBaseModule R M U(R)
    letI := sectionsBaseModule S B(M) U(S)
    letI := Module.compHom Γ(B(M), U(S)) (algebraMap R S)
    letI := IsScalarTower.of_compHom R S Γ(B(M), U(S))
    IsBaseChange S (baseChangeTorusSections S M) := by
  unfold baseChangeTorusSections
  exact (π).isBaseChange_pullbackSectionsBaseLinearOfEq M e (isPullback_baseChangeProjection R S)
    ((isAffineOpen_basicOpen_coord R 0).inf (isAffineOpen_basicOpen_coord R 1))

/-- Maps from the pullback of a quasicoherent module agree if they agree on the
original torus sections and the target restricts injectively from each chart. -/
theorem baseChangeTorusSections_hom_ext {Y : (projectiveLine S).Modules}
    (hy : ∀ i, Function.Injective (Y.presheaf.map (homOfLE (inf_basicOpen_coord_le S i)).op))
    {φ ψ : B(M) ⟶ Y} (h : ∀ x, φ.app U(S) (baseChangeTorusSections S M x) =
      ψ.app U(S) (baseChangeTorusSections S M x)) : φ = ψ := by
  let := sectionsBaseModule R M U(R)
  let := sectionsBaseModule S B(M) U(S)
  let := Module.compHom Γ(B(M), U(S)) (algebraMap R S)
  let := sectionsBaseModule S Y U(S)
  have := IsScalarTower.of_compHom R S Γ(B(M), U(S))
  let a (g : B(M) ⟶ Y) : Γ(B(M), U(S)) →ₗ[S] Γ(Y, U(S)) :=
    (((sectionsBasePresheafFunctor S).map g).app (Opposite.op U(S))).hom
  have he := (isBaseChange_baseChangeTorusSections S M).algHom_ext (a φ) (a ψ) h
  refine hom_ext_of_iSup_eq_top_of_isAffineOpen (iSup_basicOpen_coord_eq_top S)
    (isAffineOpen_basicOpen_coord S) fun i ↦ ?_
  ext x
  apply hy i
  rw [← φ.naturality_apply, ← ψ.naturality_apply]
  exact LinearMap.congr_fun he _

/-- Each new chart image is the coefficient span of the old one.
This also applies when the restrictions have kernels. -/
theorem chartRange_pullback_eq_span_baseChangeTorusSections (i : Fin 2) :
    letI := sectionsBaseModule S B(M) U(S)
    chartRange S B(M) i =
      (Submodule.span S (baseChangeTorusSections S M '' chartRange R M i) :
        Set Γ(B(M), U(S))) := by
  have he := (π).range_map_pullback_eq_span_image_of_isPullback M
    (isAffineOpen_basicOpen_coord R i) (e).ge (isPullback_baseChangeProjection R S)
    (baseChangeProjection_preimage_basicOpen_coord R S i)
    (inf_basicOpen_coord_le R i) (inf_basicOpen_coord_le S i)
  rw [funext (baseChangeTorusSections_apply S M)]
  exact he

end TauCeti.AlgebraicGeometry.projectiveLine

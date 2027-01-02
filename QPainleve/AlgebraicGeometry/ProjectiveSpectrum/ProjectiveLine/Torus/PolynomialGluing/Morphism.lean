/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Basic
public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Linear
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Extension

/-!
# Morphisms in Laurent coordinates

The Laurent map of a morphism between two glued bundles preserves
both polynomial lattices. This identifies the Hom set with the maps
preserving both lattices, compatibly with composition.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules LaurentPolynomial

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices

variable {R : Type u} [CommRing R] {M N W : Type u}
    [AddCommGroup M] [Module R[T;T⁻¹] M] [AddCommGroup N] [Module R[T;T⁻¹] N]
    [AddCommGroup W] [Module R[T;T⁻¹] W]
    (L : PolynomialLattices R M) (K : PolynomialLattices R N) (J : PolynomialLattices R W)

local notation "D(" i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R i)
local notation "U" => D(0) ⊓ D(1)
local notation "E(" A ")" => ObjectProperty.FullSubcategory.obj (bundle A)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

/-- The restriction of a bundle morphism in the two original Laurent modules. -/
def laurentMap (φ : E(L) ⟶ E(K)) : M →ₗ[R[T;T⁻¹]] N :=
  have := compatibleSMul_laurentModuleAt R E(L) E(K) 0
  K.gluedLaurentEquiv.toLinearMap.comp
    (((φ.appₗ U).restrictScalars R[T;T⁻¹]).comp L.gluedLaurentEquiv.symm.toLinearMap)

theorem laurentMap_apply (φ : E(L) ⟶ E(K)) (x : M) :
    L.laurentMap K φ x = K.gluedLaurentEquiv (φ.app U (L.gluedLaurentEquiv.symm x)) := by
  simp only [laurentMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.restrictScalars_apply, Hom.appₗ_apply]

/-- The Laurent map respects scalar multiplication on sheaf morphisms
whenever the action on the target extends its base module structure. -/
@[simp] theorem laurentMap_smul [Module R N] [IsScalarTower R R[T;T⁻¹] N]
    (r : R) (φ : E(L) ⟶ E(K)) :
    L.laurentMap K (r • φ) = r • L.laurentMap K φ := by
  let := sectionsBaseModule R E(K) U
  have := isScalarTower_laurentModule R E(K) 0
  ext x
  rw [LinearMap.smul_apply, laurentMap_apply, laurentMap_apply, Hom.smul_app_apply]
  exact K.gluedLaurentEquiv.map_smul_of_tower r _

@[simp] theorem laurentMap_gluedLaurentEquiv (φ : E(L) ⟶ E(K)) (x : Γ(E(L), U)) :
    L.laurentMap K φ (L.gluedLaurentEquiv x) = K.gluedLaurentEquiv (φ.app U x) := by
  rw [laurentMap_apply, LinearEquiv.symm_apply_apply]

@[simp] theorem laurentMap_id : L.laurentMap L (𝟙 E(L)) = LinearMap.id := by
  ext x
  simp [laurentMap_apply]

@[simp] theorem laurentMap_comp (φ : E(L) ⟶ E(K)) (ψ : E(K) ⟶ E(J)) :
    L.laurentMap J (φ ≫ ψ) = (K.laurentMap J ψ).comp (L.laurentMap K φ) := by
  ext x
  simp [laurentMap_apply]

theorem mapsTo_laurentMap_chart (φ : E(L) ⟶ E(K)) (i : Fin 2) :
    Set.MapsTo (L.laurentMap K φ) (L.chart i : Set M) (K.chart i : Set N) := by
  rw [← gluedLaurentEquiv_image_chartRange, ← gluedLaurentEquiv_image_chartRange]
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  rw [laurentMap_gluedLaurentEquiv]
  exact ⟨_, ⟨φ.app D(i) z, (Hom.naturality_apply φ _ z).symm⟩, rfl⟩

theorem laurentMap_eq_iff (φ : E(L) ⟶ E(K)) (f : M →ₗ[R[T;T⁻¹]] N) :
    L.laurentMap K φ = f ↔ ∀ z, K.gluedLaurentEquiv (φ.app U z) = f (L.gluedLaurentEquiv z) := by
  rw [LinearMap.ext_iff, L.gluedLaurentEquiv.surjective.forall]
  simp only [laurentMap_gluedLaurentEquiv]

/-- The two lattice conditions are sufficient for extension. -/
theorem existsUnique_laurentMap_eq_iff (f : M →ₗ[R[T;T⁻¹]] N) :
    (∃! φ : E(L) ⟶ E(K), L.laurentMap K φ = f) ↔
      ∀ i, Set.MapsTo f (L.chart i : Set M) (K.chart i : Set N) := by
  have := L.bundle.property.2
  have he := K.existsUnique_app_iff_mapsTo (M := E(L)) (f.comp L.gluedLaurentEquiv.toLinearMap)
  simp only [laurentMap_eq_iff, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at he ⊢
  rw [he]
  refine forall_congr' fun i ↦ ?_
  rw [← L.gluedLaurentEquiv_image_chartRange, Set.mapsTo_image_iff]
  rfl

theorem laurentMap_injective : Function.Injective (L.laurentMap K) := by
  intro φ ψ h
  exact ((L.existsUnique_laurentMap_eq_iff K _).mpr
    (L.mapsTo_laurentMap_chart K ψ)).unique h rfl

/-- Restriction to the torus identifies bundle morphisms with Laurent
maps respecting the two polynomial lattices. -/
def homEquiv : (E(L) ⟶ E(K)) ≃
    {f : M →ₗ[R[T;T⁻¹]] N // ∀ i, Set.MapsTo f (L.chart i : Set M) (K.chart i : Set N)} :=
  Equiv.ofBijective (fun φ ↦ ⟨L.laurentMap K φ, L.mapsTo_laurentMap_chart K φ⟩)
    ⟨fun _ _ h ↦ L.laurentMap_injective K (congrArg Subtype.val h), by
      rintro ⟨f, hf⟩
      obtain ⟨φ, hφ, -⟩ := (L.existsUnique_laurentMap_eq_iff K f).mpr hf
      exact ⟨φ, Subtype.ext hφ⟩⟩

@[simp] theorem homEquiv_apply (φ : E(L) ⟶ E(K)) :
    (L.homEquiv K φ).val = L.laurentMap K φ := by
  erw [homEquiv, Equiv.coe_ofBijective]

@[simp] theorem laurentMap_homEquiv_symm (f) :
    L.laurentMap K ((L.homEquiv K).symm f) = f.val :=
  congrArg Subtype.val ((L.homEquiv K).apply_symm_apply f)

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices

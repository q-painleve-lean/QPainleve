/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Basic

/-!
# Extension into a bundle glued from polynomial lattices

Test maps into a glued bundle in its original Laurent coordinates.
These tests use both chart images without any trivialization of the
source on the torus.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules LaurentPolynomial

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices

variable {R : Type u} [CommRing R] {M : (projectiveLine R).Modules}
    {N : Type u} [AddCommGroup N] [Module R[T;T⁻¹] N] (K : PolynomialLattices R N)

local notation "D(" i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R i)
local notation "U" => D(0) ⊓ D(1)
local notation "E" => ObjectProperty.FullSubcategory.obj
  (Functor.obj (Equivalence.inverse (torusLatticeEquivalence R)) (toTorusLattices K))

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

private theorem app_eq_iff (g : Γ(M, U) →ₗ[Γ(projectiveLine R, U)] Γ(E, U)) (φ : M ⟶ E) :
    (∀ x, K.gluedLaurentEquiv (φ.app U x) = K.gluedLaurentEquiv (g x)) ↔ φ.appₗ U = g := by
  simp only [K.gluedLaurentEquiv.injective.eq_iff, LinearMap.ext_iff, Hom.appₗ_apply]

variable [M.IsQuasicoherent]

/-- A Laurent map extends uniquely to the glued bundle precisely when
sections regular on each chart land in its prescribed lattice. -/
theorem existsUnique_app_iff_mapsTo (f : Γ(M, U) →ₗ[R[T;T⁻¹]] N) :
    (∃! φ : M ⟶ E, ∀ x, K.gluedLaurentEquiv (φ.app U x) = f x) ↔
      ∀ i, Set.MapsTo f (chartRange R M i) (K.chart i) := by
  let g : Γ(M, U) →ₗ[Γ(projectiveLine R, U)] Γ(E, U) :=
    { (K.gluedLaurentEquiv.symm.toLinearMap.comp f).toAddMonoidHom with
      map_smul' := map_smul_of_laurentLinear R M E 0
        (K.gluedLaurentEquiv.symm.toLinearMap.comp f) }
  have hg (x) : K.gluedLaurentEquiv (g x) = f x := K.gluedLaurentEquiv.apply_symm_apply _
  have hn := injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R
    ((torusLatticeEquivalence R).inverse.obj K.toTorusLattices).property
  have he := existsUnique_appₗ_inf_eq_iff_mapsTo_chartRange R hn g
  simp only [← K.app_eq_iff g, hg] at he
  rw [he]
  refine forall_congr' fun i ↦ ?_
  rw [Set.mapsTo_iff_image_subset, ← Set.image_subset_image_iff K.gluedLaurentEquiv.injective,
    Set.image_image, gluedLaurentEquiv_image_chartRange, Set.mapsTo_iff_image_subset]
  simp only [hg]

/-- A Laurent equivalence gives an isomorphism onto the glued bundle
exactly when the two chart images are the prescribed lattices. -/
theorem existsUnique_iso_iff_image_eq
    (hm : ∀ i, Function.Injective (M.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op))
    (f : Γ(M, U) ≃ₗ[R[T;T⁻¹]] N) :
    (∃! φ : M ≅ E, ∀ x, K.gluedLaurentEquiv (φ.hom.app U x) = f x) ↔
      ∀ i, f '' chartRange R M i = (K.chart i : Set N) := by
  let g : Γ(M, U) ≃ₗ[Γ(projectiveLine R, U)] Γ(E, U) :=
    { (f.trans K.gluedLaurentEquiv.symm).toAddEquiv with
      map_smul' := map_smul_of_laurentLinear R M E 0
        (f.trans K.gluedLaurentEquiv.symm).toLinearMap }
  have hg (x) : K.gluedLaurentEquiv (g x) = f x := K.gluedLaurentEquiv.apply_symm_apply _
  have hn := injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R
    ((torusLatticeEquivalence R).inverse.obj K.toTorusLattices).property
  have he := existsUnique_iso_appₗ_inf_eq_iff_bijOn_chartRange R hm hn g
  simp only [← K.app_eq_iff g.toLinearMap, LinearEquiv.coe_toLinearMap, hg] at he
  rw [he]
  refine forall_congr' fun i ↦ ?_
  have hi : g '' chartRange R M i = chartRange R E i ↔
      f '' chartRange R M i = (K.chart i : Set N) := by
    rw [← (Set.image_injective.mpr K.gluedLaurentEquiv.injective).eq_iff,
      Set.image_image, gluedLaurentEquiv_image_chartRange]
    simp only [hg]
  rw [← hi]
  exact g.toEquiv.image_eq_iff_bijOn.symm

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices

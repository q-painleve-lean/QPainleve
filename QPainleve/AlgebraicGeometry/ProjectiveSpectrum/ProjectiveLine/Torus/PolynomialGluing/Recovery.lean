/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Basic
public import TauCeti.Algebra.Module.ProjectiveLattice
import QPainleve.Algebra.Module.Projective.CompHom
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Recover polynomial lattices from a bundle

Given Laurent coordinates on the torus sections of a vector bundle,
the images of the two charts are finite projective polynomial lattices.
Gluing and then recovering in the canonical coordinates returns the
original pair.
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

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

private abbrev chartSectionsModule (M : (projectiveLine R).Modules) (i : Fin 2) :
    Module (Polynomial R) Γ(M, D(i)) :=
  Module.compHom Γ(M, D(i)) (affineCoordinateAlgEquiv R i).toRingEquiv.toRingHom

variable (hM : isFiniteLocallyFree (projectiveLine R) M)

local notation "P" => projectiveLine R

private def chartMap (f : Γ(M, U) ≃ₗ[R[T;T⁻¹]] N) (i : Fin 2) :
    letI := chartPolynomialModule R N i
    letI := chartSectionsModule M i
    Γ(M, D(i)) →ₗ[Polynomial R] N := by
  let := chartPolynomialModule R N i
  let := chartSectionsModule M i
  exact {
    toFun x := f (M.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op x)
    map_add' _ _ := by simp
    map_smul' p x := by
      change f (M.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op
        (affineCoordinateAlgEquiv R i p • x)) = p • _
      rw [M.map_smul, chartPolynomialModule_smul,
        ← torusCoordinateAlgEquiv_zero_symm_restrict_affineCoordinateAlgEquiv,
        ← _root_.map_smul f, laurentModuleAt_smul R _ 0, AlgEquiv.apply_symm_apply] }

private theorem coe_range_chartMap (f : Γ(M, U) ≃ₗ[R[T;T⁻¹]] N) (i : Fin 2) :
    letI := chartPolynomialModule R N i
    letI := chartSectionsModule M i
    (LinearMap.range (chartMap f i) : Set N) = f '' chartRange R M i := by
  let := chartPolynomialModule R N i
  let := chartSectionsModule M i
  rw [LinearMap.coe_range, chartRange, ← Set.range_comp]
  rfl

include hM in
private theorem chartMap_finite_projective (f : Γ(M, U) ≃ₗ[R[T;T⁻¹]] N) (i : Fin 2) :
    letI := chartPolynomialModule R N i
    letI := chartSectionsModule M i
    Module.Finite (Polynomial R) (LinearMap.range (chartMap f i)) ∧
      Module.Projective (Polynomial R) (LinearMap.range (chartMap f i)) := by
  have := hM.2
  obtain ⟨_, _⟩ := (M.isFiniteLocallyFree_iff_forall_isAffineOpen.mp hM) _
    (isAffineOpen_basicOpen_coord R i)
  let := chartPolynomialModule R N i
  let := chartSectionsModule M i
  obtain ⟨_, _⟩ := Module.finite_projective_compHom (affineCoordinateAlgEquiv R i).toRingEquiv
    Γ(M, D(i))
  have hi : Function.Injective (chartMap f i) :=
    f.injective.comp (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R hM i)
  let e := LinearEquiv.ofInjective (chartMap f i) hi
  exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩

/-- The two polynomial lattices of a vector bundle in any Laurent coordinates. -/
def ofBundle (f : Γ(M, U) ≃ₗ[R[T;T⁻¹]] N) : PolynomialLattices R N where
  chart i :=
    letI := chartPolynomialModule R N i
    letI := chartSectionsModule M i
    LinearMap.range (chartMap f i)
  finite i := (chartMap_finite_projective hM f i).1
  projective i := (chartMap_finite_projective hM f i).2
  localized i := by
    let := chartPolynomialModule R N i
    let := Module.compHom N (torusCoordinateAlgEquiv R 0).symm.toRingEquiv.toRingHom
    apply (isLocalizedModule_iff_span_eq_top i _).mpr
    rw [coe_range_chartMap]
    let g : Γ(M, U) →ₗ[Γ(P, U)] N :=
      { f.toAddEquiv.toAddMonoidHom with
        map_smul' := by
          intro c x
          change f (c • x) = (torusCoordinateAlgEquiv R 0).symm c • f x
          rw [← _root_.map_smul, laurentModuleAt_smul R _ 0, AlgEquiv.apply_symm_apply] }
    exact Submodule.span_image_eq_top_of_surjective (f := g)
      (((torusLatticeEquivalence R).functor.obj ⟨M, hM⟩).obj.span i) f.surjective

@[simp] theorem coe_ofBundle_chart (f : Γ(M, U) ≃ₗ[R[T;T⁻¹]] N) (i : Fin 2) :
    ((ofBundle hM f).chart i : Set N) = f '' chartRange R M i :=
  coe_range_chartMap f i

@[simp] theorem mem_ofBundle_chart (f : Γ(M, U) ≃ₗ[R[T;T⁻¹]] N) (i : Fin 2) {x : N} :
    x ∈ (ofBundle hM f).chart i ↔ f.symm x ∈ chartRange R M i := by
  rw [← SetLike.mem_coe, coe_ofBundle_chart]
  exact Set.mem_image_iff_of_inverse f.symm_apply_apply f.apply_symm_apply

@[simp] theorem ofBundle_gluedLaurentEquiv :
    ofBundle ((torusLatticeEquivalence R).inverse.obj K.toTorusLattices).property
      K.gluedLaurentEquiv = K := by
  apply PolynomialLattices.ext
  intro i
  apply SetLike.coe_injective
  rw [coe_ofBundle_chart, gluedLaurentEquiv_image_chartRange]

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R]

local notation "D(" i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

variable {M : (projectiveLine R).Modules}
    (hM : isFiniteLocallyFree (projectiveLine R) M) (i : Fin 2)

/-- At each end, the regular sections of a vector bundle form a finite
projective polynomial lattice inside the torus sections. -/
def chartPolynomialLattice :
    letI := chartPolynomialModule R Γ(M, U) i
    letI := laurentModuleAt R M i
    letI := isScalarTower_chartPolynomialModule_laurentModuleAt R M i
    ProjectiveLattice (Polynomial R) R[T;T⁻¹] Γ(M, U) := by
  let K := PolynomialLattices.ofBundle hM (LinearEquiv.refl R[T;T⁻¹] Γ(M, U))
  let := chartPolynomialModule R Γ(M, U) i
  let P := K.chart i
  have hp := K.localized i
  have hfg := K.finite i
  have hproj := K.projective i
  let := laurentModuleAt R M i
  have := isScalarTower_chartPolynomialModule_laurentModuleAt R M i
  have hi := IsLocalizedModule.isBaseChange (Submonoid.powers Polynomial.X) R[T;T⁻¹]
    P.subtype
  exact
    { toSubmodule := P
      fg := Module.Finite.iff_fg.mp hfg
      projective := hproj
      span_eq_top := by
        simpa only [← LinearMap.coe_range, Submodule.range_subtype] using hi.span_range_eq_top }

@[simp] theorem coe_chartPolynomialLattice :
    (chartPolynomialLattice hM i : Set Γ(M, U)) = chartRange R M i := by
  change ((PolynomialLattices.ofBundle hM (LinearEquiv.refl R[T;T⁻¹] Γ(M, U))).chart i :
    Set Γ(M, U)) = chartRange R M i
  rw [PolynomialLattices.coe_ofBundle_chart]
  exact Set.image_id _

@[simp] theorem mem_chartPolynomialLattice (x : Γ(M, U)) :
    x ∈ chartPolynomialLattice hM i ↔ x ∈ chartRange R M i := by
  rw [← SetLike.mem_coe, coe_chartPolynomialLattice]

end TauCeti.AlgebraicGeometry.projectiveLine

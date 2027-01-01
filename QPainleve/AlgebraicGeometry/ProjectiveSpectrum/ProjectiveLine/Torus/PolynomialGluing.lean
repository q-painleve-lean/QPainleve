/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Gluing
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Sections
import QPainleve.Algebra.Module.LocalizedModule.Span

/-!
# Gluing polynomial lattices in Laurent coordinates

The first chart acts by evaluating polynomials at the Laurent variable, the
second by evaluation at its inverse. The resulting torus lattices are available
directly for pullback and the gluing comparisons.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry LaurentPolynomial Module

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R] (M : Type*) [AddCommGroup M] [Module R[T;T⁻¹] M]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

/-- The polynomial action on the common module in the parameter of chart `i`. -/
@[instance_reducible, expose] def chartPolynomialModule (i : Fin 2) : Module (Polynomial R) M :=
  Module.compHom M (Polynomial.aeval (R := R) (T (if i = 0 then 1 else -1) : R[T;T⁻¹])).toRingHom

/-- The parameter of either chart acts by its signed Laurent monomial. -/
theorem chartPolynomialModule_smul_X (i : Fin 2) (x : M) :
    letI := chartPolynomialModule R M i
    (Polynomial.X : Polynomial R) • x = (T (if i = 0 then 1 else -1) : R[T;T⁻¹]) • x := by
  change Polynomial.aeval (T (if i = 0 then 1 else -1) : R[T;T⁻¹])
    (Polynomial.X : Polynomial R) • x = _
  rw [Polynomial.aeval_X]

/-- Two finite projective polynomial lattices in a single Laurent module, using
the variable at zero and the inverse variable at infinity. -/
structure PolynomialLattices where
  /-- The two submodules in their respective polynomial coordinates. -/
  chart : ∀ i : Fin 2, letI := chartPolynomialModule R M i
                       Submodule (Polynomial R) M
  /-- Each chart is finite over its own polynomial ring. -/
  finite : ∀ i, Module.Finite (Polynomial R) (chart i)
  /-- Each chart is projective over its own polynomial ring. -/
  projective : ∀ i, Projective (Polynomial R) (chart i)
  /-- The embedded chart becomes the common module upon inverting its parameter. -/
  localized : ∀ i, letI := chartPolynomialModule R M i
                   IsLocalizedModule (Submonoid.powers Polynomial.X) (chart i).subtype

namespace PolynomialLattices

attribute [local instance] Scheme.algebraOfOver laurentModule

private abbrev inverseTorusCoordinate := (torusCoordinateAlgEquiv R 0).symm.toRingEquiv

variable {R} {M : Type u} [AddCommGroup M] [Module R[T;T⁻¹] M] (L : PolynomialLattices R M)

private theorem span_chart (i : Fin 2) :
    let := Module.compHom M (inverseTorusCoordinate R).toRingHom
    Submodule.span Γ(P, U) (L.chart i : Set M) = ⊤ := by
  let := Module.compHom M (inverseTorusCoordinate R).toRingHom
  let := chartPolynomialModule R M i
  let coord := (torusCoordinateAlgEquiv R i).toRingEquiv
  let := (coord.toRingHom.comp (algebraMap (Polynomial R) R[T;T⁻¹])).toAlgebra
  have : IsLocalization.Away (Polynomial.X : Polynomial R) Γ(P, U) :=
    (IsLocalization.isLocalization_iff_of_ringEquiv (Submonoid.powers Polynomial.X)
      coord).mp inferInstance
  have : IsScalarTower (Polynomial R) Γ(P, U) M := by
    apply IsScalarTower.of_algebraMap_smul
    intro p x
    change (torusCoordinateAlgEquiv R 0).symm
      (torusCoordinateAlgEquiv R i (algebraMap (Polynomial R) R[T;T⁻¹] p)) • x = _
    rw [algebraMap_eq_toLaurent, ← restrict_affineCoordinateAlgEquiv,
      torusCoordinateAlgEquiv_zero_symm_restrict_affineCoordinateAlgEquiv]
    rfl
  have hs := (LinearMap.isLocalizedModule_iff_span_range_eq_top (A := Γ(P, U))
    (Submonoid.powers Polynomial.X) (L.chart i).subtype Subtype.val_injective).mp (L.localized i)
  exact (congrArg (Submodule.span Γ(P, U)) Subtype.range_coe.symm).trans hs

private theorem finite_projective_chart (i : Fin 2) :
    let := Module.compHom (L.chart i) (affineCoordinateAlgEquiv R i).symm.toRingEquiv.toRingHom
    Module.Finite Γ(P, D(i)) (L.chart i) ∧ Projective Γ(P, D(i)) (L.chart i) := by
  let b := (affineCoordinateAlgEquiv R i).symm.toRingEquiv
  let := Module.compHom (L.chart i) b.toRingHom
  have := RingHomInvPair.of_ringEquiv b
  have := RingHomInvPair.of_ringEquiv_symm b
  let g : L.chart i ≃ₛₗ[(b : Γ(P, D(i)) →+* Polynomial R)] L.chart i :=
    { Equiv.refl _ with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have := L.finite i
  have := L.projective i
  exact ⟨Module.Finite.compHom_of_surjective b.toRingHom b.surjective, Projective.of_equiv g.symm⟩

/-- Transport polynomial lattices to the restriction maps of the structure sheaf.
The overlap is the original module and both restriction maps are inclusions. -/
@[expose] def toTorusLattices : TorusLattices R := by
  let := Module.compHom M (torusCoordinateAlgEquiv R 0).symm.toRingEquiv.toRingHom
  let chart (i : Fin 2) : ModuleCat.{u} Γ(P, D(i)) :=
    letI := Module.compHom (L.chart i) (affineCoordinateAlgEquiv R i).symm.toRingEquiv.toRingHom
    ModuleCat.of Γ(P, D(i)) (L.chart i)
  let res (i : Fin 2) :=
    letI := Module.compHom (L.chart i) (affineCoordinateAlgEquiv R i).symm.toRingEquiv.toRingHom
    let restrictionMap := ((P).presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op).hom
    show L.chart i →ₛₗ[restrictionMap] M from
    { toFun := Subtype.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := by
        intro r x
        obtain ⟨p, rfl⟩ := (affineCoordinateAlgEquiv R i).surjective r
        let := chartPolynomialModule R M i
        change ((affineCoordinateAlgEquiv R i).symm (affineCoordinateAlgEquiv R i p)) •
          (x : L.chart i).val = (torusCoordinateAlgEquiv R 0).symm
            ((P).presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op
              (affineCoordinateAlgEquiv R i p)) • (x : L.chart i).val
        rw [AlgEquiv.symm_apply_apply,
          torusCoordinateAlgEquiv_zero_symm_restrict_affineCoordinateAlgEquiv]
        rfl }
  exact ⟨⟨ModuleCat.of _ M, chart, res, fun i ↦ Subtype.val_injective, by
    intro i
    change Submodule.span Γ(P, U) (Set.range (L.chart i).subtype) = ⊤
    exact (congrArg (Submodule.span Γ(P, U)) Subtype.range_coe).trans (L.span_chart i)⟩,
    by exact (ModuleCat.LatticeFamily.isFiniteProjective_iff _).mpr L.finite_projective_chart⟩

@[simp] theorem toTorusLattices_res_apply (i : Fin 2) (x : L.chart i) :
    L.toTorusLattices.obj.res i x = x.val := rfl

@[simp] theorem range_toTorusLattices_res (i : Fin 2) :
    Set.range (L.toTorusLattices.obj.res i) = (L.chart i : Set M) := Subtype.range_coe

local notation "E" => ObjectProperty.FullSubcategory.obj
  (Functor.obj (Equivalence.inverse (torusLatticeEquivalence R)) (toTorusLattices L))

/-- The canonical torus comparison for the glued bundle, linear over Laurent polynomials. -/
def gluedLaurentEquiv : Γ(E, U) ≃ₗ[R[T;T⁻¹]] M :=
  let f := gluedTorusEquiv R L.toTorusLattices
  { f.toAddEquiv with
    map_smul' := by
      intro p x
      change f (p • x) = p • (show M from f x)
      rw [laurentModule_smul, map_smul]
      change (torusCoordinateAlgEquiv R 0).symm (torusCoordinateAlgEquiv R 0 p) •
        (show M from f x) = _
      rw [AlgEquiv.symm_apply_apply] }

theorem gluedLaurentEquiv_apply (x : Γ(E, U)) :
    L.gluedLaurentEquiv x = gluedTorusEquiv R L.toTorusLattices x := by rfl

theorem gluedLaurentEquiv_symm_apply (x : M) :
    L.gluedLaurentEquiv.symm x = (gluedTorusEquiv R L.toTorusLattices).symm x := by rfl

/-- The same Laurent-linear comparison recovers both chart lattices. -/
@[simp] theorem gluedLaurentEquiv_image_chartRange (i : Fin 2) :
    L.gluedLaurentEquiv '' chartRange R E i = (L.chart i : Set M) :=
  (gluedTorusEquiv_image_chartRange R L.toTorusLattices i).trans (L.range_toTorusLattices_res i)

end PolynomialLattices

end TauCeti.AlgebraicGeometry.projectiveLine

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.BaseAction

/-! # Scalars of relative difference connections over an affine base -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {S : Type u} [CommRing S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]

open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

variable {σ : X ⟶ X} [σ.IsOver (Spec (.of R))] {I : X.IdealSheafData}
    (E : RelativeDifferenceConnection σ I)

/-- A base scalar acts on a connection over an affine scheme. -/
def scalarHom (c : R) : E ⟶ E :=
  (baseAction E (X ↘ Spec (.of R)) HomIsOver.comp_over
    ((Scheme.ΓSpecIso (.of R)).inv c)).asHom

/-- An affine scalar acts through its associated global section on the base. -/
theorem scalarHom_def (c : R) :
    scalarHom E c = (baseAction E (X ↘ Spec (.of R)) HomIsOver.comp_over
      ((Scheme.ΓSpecIso (.of R)).inv c)).asHom := by rfl

/-- Its underlying morphism is the corresponding multiple of the identity. -/
@[simp] theorem scalarHom_hom (c : R) :
    (scalarHom E c).hom.hom.hom = c • 𝟙 E.sheaf.obj := by
  rw [scalarHom, baseAction_asHom_hom, smul_eq_comp_globalSectionsSmul, Category.id_comp,
    baseRingToGlobalSections_apply]

/-- Zero acts by the zero morphism. -/
@[simp] theorem scalarHom_zero :
    scalarHom E (0 : R) = 0 := by
  unfold scalarHom
  rw [map_zero, map_zero]
  rfl

/-- One acts by the identity. -/
@[simp] theorem scalarHom_one :
    scalarHom E (1 : R) = 𝟙 E := by
  unfold scalarHom
  rw [map_one, map_one]
  rfl

/-- Addition of scalars gives addition of horizontal morphisms. -/
theorem scalarHom_add (r s : R) :
    scalarHom E (r + s) = scalarHom E r + scalarHom E s := by
  unfold scalarHom
  rw [map_add, map_add]
  rfl

/-- Multiplication of scalars gives composition of horizontal morphisms. -/
theorem scalarHom_mul (r s : R) :
    scalarHom E (r * s) = scalarHom E s ≫ scalarHom E r := by
  unfold scalarHom
  rw [map_mul, map_mul]
  rfl

/-- The action of the units of the base ring on a relative difference connection. -/
def scalarAut (R : Type u) [CommRing R] [X.Over (Spec (.of R))] [σ.IsOver (Spec (.of R))] :
    Rˣ →* Aut E :=
  (baseAut E (X ↘ Spec (.of R)) HomIsOver.comp_over).comp
    (Units.map (Scheme.ΓSpecIso (.of R)).inv.hom.toMonoidHom)

/-- A unit acts through its image in the global sections of the affine base. -/
theorem scalarAut_apply (c : Rˣ) :
    scalarAut E R c = baseAut E (X ↘ Spec (.of R)) HomIsOver.comp_over
      (c.map (Scheme.ΓSpecIso (.of R)).inv.hom.toMonoidHom) := by rfl

/-- The morphism of the automorphism induced by a unit is its scalar action. -/
@[simp] theorem scalarAut_hom (c : Rˣ) : (scalarAut E R c).asIso.hom = scalarHom E (c : R) := by
  rw [scalarAut_apply, baseAut_hom, scalarHom_def]
  rfl

/-- The inverse automorphism acts by the inverse unit. -/
@[simp] theorem scalarAut_inv (c : Rˣ) :
    (scalarAut E R c).asIso.inv = scalarHom E (↑c⁻¹ : R) := by
  simpa only [map_inv, Aut.inv_asIso, Iso.symm_hom] using scalarAut_hom E c⁻¹

/-- Every horizontal morphism commutes with the action of the base ring. -/
@[reassoc] theorem scalarHom_naturality {F : RelativeDifferenceConnection σ I} (f : E ⟶ F) (c : R) :
    scalarHom E c ≫ f = f ≫ scalarHom F c :=
  baseAction_naturality E (X ↘ Spec (.of R)) HomIsOver.comp_over f
    ((Scheme.ΓSpecIso (.of R)).inv c)

/-- Pullback takes a scalar endomorphism to the endomorphism of the image scalar. -/
theorem map_scalarHom {τ : Y ⟶ Y} [τ.IsOver (Spec (.of S))]
    (p : Y ⟶ X) (e : p ≫ σ = τ ≫ p) (φ : R →+* S)
    (hp : p ≫ X ↘ Spec (.of R) = Y ↘ Spec (.of S) ≫ Spec.map (CommRingCat.ofHom φ))
    (c : R) :
    (pullback p e I).map (scalarHom E c) = scalarHom ((pullback p e I).obj E) (φ c) := by
  unfold scalarHom
  rw [map_baseAction E _ _ HomIsOver.comp_over (show CommSq p _ _ _ from ⟨hp⟩) e,
    ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  rfl

/-- Pullback transports the action through the homomorphism on units. -/
theorem mapAut_scalarAut {τ : Y ⟶ Y} [τ.IsOver (Spec (.of S))]
    (p : Y ⟶ X) (e : p ≫ σ = τ ≫ p) (φ : R →+* S)
    (hp : p ≫ X ↘ Spec (.of R) = Y ↘ Spec (.of S) ≫ Spec.map (CommRingCat.ofHom φ))
    (c : Rˣ) :
    (pullback p e I).mapAut E (scalarAut E R c) =
      scalarAut ((pullback p e I).obj E) S (c.map φ.toMonoidHom) := by
  apply Aut.ext
  apply Iso.ext
  change (pullback p e I).map (scalarAut E R c).asIso.hom = _
  rw [scalarAut_hom, scalarAut_hom]
  exact map_scalarHom E p e φ hp c

variable {F : RelativeDifferenceConnection σ I}

/-- Identify the ring of horizontal endomorphisms with the coefficient ring
using the given scalar action, without choosing a frame. -/
def scalarEndEquiv (h : Function.Bijective (scalarHom E (R := R))) : R ≃+* End E := by
  let a := (baseAction E (X ↘ Spec (.of R)) HomIsOver.comp_over).comp
    (Scheme.ΓSpecIso (.of R)).inv.hom
  refine RingEquiv.ofBijective a ?_
  rw [← Equiv.comp_bijective a (End.homEquiv (X := E))]
  convert h using 1
  funext c
  rw [scalarHom_def]
  rfl

variable {E} (h : Function.Bijective (scalarHom E (R := R)))

@[simp] theorem scalarEndEquiv_apply_asHom (c : R) :
    (scalarEndEquiv E h c).asHom = scalarHom E c := by
  rw [scalarHom_def]
  rfl

@[simp] theorem scalarHom_scalarEndEquiv_symm (f : End E) :
    scalarHom E ((scalarEndEquiv E h).symm f) = f.asHom := by
  rw [← scalarEndEquiv_apply_asHom h, RingEquiv.apply_symm_apply]

@[simp] theorem scalarEndEquiv_symm_of_scalarHom (c : R) :
    (scalarEndEquiv E h).symm (.of (scalarHom E c)) = c := by
  apply (scalarEndEquiv E h).injective
  rw [RingEquiv.apply_symm_apply]
  exact End.ext (scalarEndEquiv_apply_asHom h c).symm

/-- An endomorphism is invertible exactly when its coefficient is a unit. -/
theorem isUnit_scalarEndEquiv_symm_iff (f : End E) :
    IsUnit ((scalarEndEquiv E h).symm f) ↔ IsIso f.asHom := by
  rw [MulEquiv.isUnit_map, isUnit_iff_isIso]

/-- The coefficient of an endomorphism is independent of the chosen
identification of isomorphic families. -/
theorem scalarEndEquiv_symm_conj (hF : Function.Bijective (scalarHom F (R := R)))
    (i : E ≅ F) (f : End E) :
    (scalarEndEquiv F hF).symm (i.conj f) = (scalarEndEquiv E h).symm f := by
  obtain ⟨c, rfl⟩ := (scalarEndEquiv E h).surjective f
  rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_eq]
  apply End.ext
  rw [Iso.conj_apply_asHom, scalarEndEquiv_apply_asHom, scalarEndEquiv_apply_asHom,
    scalarHom_naturality, Iso.inv_hom_id_assoc]

/-- Extraction of the scalar commutes with any equivariant pullback for
which both endomorphism rings consist of scalars. -/
theorem scalarEndEquiv_symm_mapEnd {τ : Y ⟶ Y} [τ.IsOver (Spec (.of S))]
    (p : Y ⟶ X) (e : p ≫ σ = τ ≫ p) (φ : R →+* S)
    (hp : p ≫ X ↘ Spec (.of R) = Y ↘ Spec (.of S) ≫ Spec.map (CommRingCat.ofHom φ))
    (hY : Function.Bijective (scalarHom ((pullback p e I).obj E) (R := S))) (f : End E) :
    (scalarEndEquiv _ hY).symm ((pullback p e I).mapEnd E f) =
      φ ((scalarEndEquiv E h).symm f) := by
  obtain ⟨c, rfl⟩ := (scalarEndEquiv E h).surjective f
  rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_eq]
  apply End.ext
  change (pullback p e I).map (scalarEndEquiv E h c).asHom = _
  rw [scalarEndEquiv_apply_asHom, scalarEndEquiv_apply_asHom, map_scalarHom E p e φ hp]

variable (E)

/-- Passing to units of the scalar action identifies the base units
with all automorphisms as soon as the scalar action is bijective. -/
theorem bijective_scalarAut_of_bijective_scalarHom
    (h : Function.Bijective (scalarHom E (R := R))) :
    Function.Bijective (scalarAut E R) := by
  let a := (scalarEndEquiv E h).toMonoidHom
  have he : scalarAut E R = (Aut.unitsEndEquivAut E).toMonoidHom.comp (Units.map a) := by
    apply MonoidHom.ext
    intro c
    apply Aut.ext
    apply Iso.ext
    change (scalarAut E R c).asIso.hom = (scalarEndEquiv E h (c : R)).asHom
    rw [scalarAut_hom, scalarEndEquiv_apply_asHom]
  rw [he]
  exact (Aut.unitsEndEquivAut E).bijective.comp (Units.map_bijective (f := a)
    (scalarEndEquiv E h).bijective)

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

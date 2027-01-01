/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Scalar.Basic
import QPainleve.CategoryTheory.Linear.MapScalar

/-! # Scalar automorphisms and comparison of isomorphisms -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {S : Type u} [CommRing S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

variable {σ : X ⟶ X} [σ.IsOver (Spec (.of R))] {I : X.IdealSheafData}
    (E : RelativeDifferenceConnection σ I)

variable {F : RelativeDifferenceConnection σ I}

/-- Scalar comparison of horizontal morphisms can be checked on the underlying modules. -/
theorem scalarHom_comp_eq_iff (i j : E ⟶ F) (c : R) :
    scalarHom E c ≫ i = j ↔ c • i.hom.hom.hom = j.hom.hom.hom := by
  have he : (scalarHom E c ≫ i).hom.hom.hom = c • i.hom.hom.hom := by
    change (scalarHom E c).hom.hom.hom ≫ i.hom.hom.hom = _
    rw [scalarHom_hom, Linear.smul_comp, Category.id_comp]
  rw [← he]
  exact ⟨fun h ↦ congrArg (fun f ↦ f.hom.hom.hom) h,
    fun h ↦ hom_ext (ObjectProperty.hom_ext _ h)⟩

/-- A fixed isomorphism freely generates the horizontal maps to its
target exactly when the endomorphisms are the base scalars. -/
theorem bijective_scalarHom_iff_existsUnique (i : E ≅ F) :
    Function.Bijective (scalarHom E (R := R)) ↔
      ∀ j : E ⟶ F, ∃! c : R, scalarHom E c ≫ i.hom = j := by
  let e := Iso.homCongr (Iso.refl E) i
  rw [← Equiv.comp_bijective (scalarHom E (R := R)) e, Function.bijective_iff_existsUnique]
  simp only [Function.comp_apply, e, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp]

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
  have he : ⇑(scalarAut E R) = (Aut.unitsEndEquivAut E) ∘ (Units.map a) := by
    funext c
    apply Aut.ext
    apply Iso.ext
    rw [scalarAut_hom]
    exact (scalarEndEquiv_apply_asHom h (c : R)).symm
  rw [he]
  exact (Aut.unitsEndEquivAut E).bijective.comp (Units.map_bijective (f := a)
    (scalarEndEquiv E h).bijective)

/-- Given a single isomorphism, the unit action accounts for all
automorphisms uniquely iff every isomorphism to this target is a unique unit multiple of it. -/
theorem bijective_scalarAut_iff_existsUnique (i : E ≅ F) :
    Function.Bijective (scalarAut E R) ↔
      ∀ j : E ≅ F, ∃! c : Rˣ, scalarHom E (c : R) ≫ i.hom = j.hom := by
  let e : Aut E ≃ (E ≅ F) := Aut.isoEquiv.trans (Iso.isoCongrRight i)
  rw [← Equiv.comp_bijective (scalarAut E R) e,
    Function.bijective_iff_existsUnique]
  refine forall_congr' fun j ↦ existsUnique_congr fun c ↦ ?_
  change ((Iso.refl E).symm ≪≫ (scalarAut E R c).asIso ≪≫ i) = j ↔ _
  rw [Iso.refl_symm, Iso.refl_trans, Iso.ext_iff, Iso.trans_hom, scalarAut_hom]

/-- The canonical map on units is bijective precisely when each
automorphism acts on the bundle as a unique unit. -/
theorem bijective_scalarAut_iff :
    Function.Bijective (scalarAut E R) ↔
      ∀ a : E ≅ E, ∃! c : Rˣ, (c : R) • 𝟙 E.sheaf.obj = a.hom.hom.hom.hom := by
  rw [bijective_scalarAut_iff_existsUnique E (Iso.refl E)]
  refine forall_congr' fun a ↦ existsUnique_congr fun c ↦ ?_
  rw [scalarHom_comp_eq_iff]
  rfl

/-- Compare two pulled-back morphisms on the pullbacks of the underlying modules,
without choosing trivialisations of the bundles. -/
theorem scalarHom_comp_map_eq_iff {τ : Y ⟶ Y} [τ.IsOver (Spec (.of S))]
    (p : Y ⟶ X) (e : p ≫ σ = τ ≫ p) (f g : E ⟶ F) (c : S) :
    let D := pullback p e I
    scalarHom (D.obj E) c ≫ D.map f = D.map g ↔
      c • (Scheme.Modules.pullback p).map f.hom.hom.hom =
        (Scheme.Modules.pullback p).map g.hom.hom.hom := by
  dsimp only
  rw [scalarHom_comp_eq_iff, pullback_map_hom, pullback_map_hom]
  exact (FiniteLocallyFreeSheaf.pullbackCompιIso p).smul_map_eq_map_iff
    c f.hom.hom g.hom.hom

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

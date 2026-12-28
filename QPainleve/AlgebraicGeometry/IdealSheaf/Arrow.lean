/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import QPainleve.AlgebraicGeometry.IdealSheaf.BaseChange
import QPainleve.CategoryTheory.Arrow
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Over

/-!
# Isomorphisms of closed immersions over a base

The ambient isomorphism determines the map on a closed subscheme. The lift
exists precisely when the defining ideals agree under pullback.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.IsClosedImmersion

open Scheme.IdealSheafData

universe u

variable {S : Scheme.{u}} {A B : Arrow (Over S)}

variable (A B) [IsClosedImmersion A.hom.left] [IsClosedImmersion B.hom.left]

/-- An ambient isomorphism preserving the defining ideals lifts uniquely over the base. -/
theorem existsUnique_arrowIso_of_comap_ker (g : A.right.left ≅ B.right.left)
    (hover : g.hom ≫ B.right.hom = A.right.hom)
    (hker : B.hom.left.ker.comap g.hom = A.hom.left.ker) :
    ∃! e : A ≅ B, e.hom.right.left = g.hom := by
  obtain ⟨d, hd⟩ := exists_iso_of_comap_ker g A.hom.left B.hom.left hker
  have hov : d.hom ≫ B.left.hom = A.left.hom := by
    rw [← Over.w B.hom, ← Category.assoc, hd, Category.assoc, hover, Over.w A.hom]
  let e := Arrow.isoMk (Over.isoMk d hov) (Over.isoMk g hover) (by ext1; exact hd)
  exact ⟨e, rfl, fun _ h ↦ Iso.ext (Arrow.right_left_injective h)⟩

/-- A closed immersion is canonically isomorphic over its ambient scheme to the inclusion
of the closed subscheme defined by its kernel. -/
noncomputable def imageArrowIso (C : Arrow (Over S))
    [IsClosedImmersion C.hom.left] :
    C ≅ Arrow.mk (C.hom.left.ker.subschemeι.asOver S) := by
  have : IsIso C.hom.toImageOver.left := by rw [Over.Hom.toImageOver_left]; infer_instance
  letI : IsIso C.hom.toImageOver := Over.isIso_of_isIso_left C.hom.toImageOver
  let e := asIso C.hom.toImageOver
  have hi : C.hom.left.ker.subschemeι.asOver S = C.hom.imageιOver :=
    Over.OverMorphism.ext C.hom.imageιOver_left.symm
  refine Arrow.isoMk e (Iso.refl _) ?_
  change C.hom.toImageOver ≫ C.hom.left.ker.subschemeι.asOver S = C.hom ≫ 𝟙 _
  rw [hi]
  exact C.hom.toImageOver_imageιOver.trans (Category.comp_id _).symm

variable (C : Arrow (Over S)) [IsClosedImmersion C.hom.left]

@[simp]
theorem imageArrowIso_hom_left_left :
    (imageArrowIso C).hom.left.left = C.hom.left.toImage :=
  C.hom.toImageOver_left

@[simp]
theorem imageArrowIso_hom_right :
    (imageArrowIso C).hom.right = 𝟙 C.right := (rfl)

@[simp]
theorem imageArrowIso_inv_left_left :
    (imageArrowIso C).inv.left.left = inv C.hom.left.toImage := by
  refine IsIso.eq_inv_of_inv_hom_id (f := C.hom.left.toImage) ?_
  erw [← imageArrowIso_hom_left_left C]
  exact Over.inv_left_hom_left (Arrow.leftFunc.mapIso (imageArrowIso C))

@[simp]
theorem imageArrowIso_inv_right :
    (imageArrowIso C).inv.right = 𝟙 C.right := (rfl)

/-- A property of the structure map invariant under isomorphism passes between
a closed immersion over the base and its scheme-theoretic image. -/
theorem image_over_iff (P : MorphismProperty Scheme.{u}) [P.RespectsIso] :
    P (C.hom.left.ker.subscheme ↘ S) ↔ P C.left.hom :=
  (P.over_iso_iff (Arrow.leftFunc.mapIso (imageArrowIso C))).symm

section

variable {A B C}

omit [IsClosedImmersion A.hom.left] [IsClosedImmersion B.hom.left] in
/-- An isomorphism of arrows identifies their kernel ideals. -/
theorem comap_ker_arrowIso (e : A ≅ B) :
    B.hom.left.ker.comap e.hom.right.left = A.hom.left.ker := by
  let d := (Arrow.leftFunc ⋙ Over.forget S).mapIso e
  let g := (Arrow.rightFunc ⋙ Over.forget S).mapIso e
  have hw : d.hom ≫ B.hom.left = A.hom.left ≫ g.hom :=
    congrArg Over.Hom.left (Arrow.w e.hom)
  change B.hom.left.ker.comap g.hom = _
  rw [← A.hom.left.comap_ker_comp_of_isClosedImmersion g.hom, ← hw, Scheme.Hom.ker_comp_of_isIso]

/-- Isomorphisms of closed immersions correspond to isomorphisms of their image
inclusions over the base. -/
noncomputable def mapImageArrowIso :
    (A ≅ B) ≃ (Arrow.mk (A.hom.left.ker.subschemeι.asOver S) ≅
      Arrow.mk (B.hom.left.ker.subschemeι.asOver S)) :=
  Iso.isoCongr (imageArrowIso A) (imageArrowIso B)

@[simp]
theorem mapImageArrowIso_hom_right (e : A ≅ B) :
    (mapImageArrowIso e).hom.right = e.hom.right := by
  change 𝟙 A.right ≫ e.hom.right ≫ 𝟙 B.right = _
  simp

/-- The canonical image comparisons intertwine the two arrow isomorphisms. -/
theorem imageArrowIso_trans_mapImageArrowIso (e : A ≅ B) :
    imageArrowIso A ≪≫ mapImageArrowIso e = e ≪≫ imageArrowIso B := by
  simp [mapImageArrowIso]

@[simp]
theorem mapImageArrowIso_refl :
    mapImageArrowIso (Iso.refl A) = Iso.refl _ := by
  simp [mapImageArrowIso]

@[simp]
theorem mapImageArrowIso_symm (e : A ≅ B) :
    mapImageArrowIso e.symm = (mapImageArrowIso e).symm := by
  ext1
  simp [mapImageArrowIso]

@[simp]
theorem mapImageArrowIso_trans (e : A ≅ B) (f : B ≅ C) :
    mapImageArrowIso (e ≪≫ f) = mapImageArrowIso e ≪≫ mapImageArrowIso f := by
  ext1
  simp [mapImageArrowIso]

end

/-- An isomorphism of image inclusions lifts uniquely, preserving the ambient map
and the entire isomorphism on the images. -/
theorem existsUnique_arrowIso_of_image
    (e : Arrow.mk (A.hom.left.ker.subschemeι.asOver S) ≅
      Arrow.mk (B.hom.left.ker.subschemeι.asOver S)) :
    ∃! f : A ≅ B, f.hom.right = e.hom.right ∧ mapImageArrowIso f = e := by
  let E := mapImageArrowIso (A := A) (B := B)
  have hf := E.apply_symm_apply e
  have hr : (E.symm e).hom.right = e.hom.right := by
    exact (mapImageArrowIso_hom_right (E.symm e)).symm.trans (congrArg (·.hom.right) hf)
  exact ⟨E.symm e, ⟨hr, hf⟩, fun _ h ↦ E.injective (h.2.trans hf.symm)⟩

end AlgebraicGeometry.IsClosedImmersion

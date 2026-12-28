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
  let i := asIso C.hom.left.toImage
  exact Arrow.isoMk (Over.isoMk i (comp_over C.hom.left.toImage S))
    (Iso.refl _) (by ext1; exact C.hom.left.toImage_imageι.trans (Category.comp_id _).symm)

variable (C : Arrow (Over S)) [IsClosedImmersion C.hom.left]

@[simp]
theorem imageArrowIso_hom_left_left :
    (imageArrowIso C).hom.left.left = C.hom.left.toImage := (rfl)

@[simp]
theorem imageArrowIso_hom_right :
    (imageArrowIso C).hom.right = 𝟙 C.right := (rfl)

@[simp]
theorem imageArrowIso_inv_left_left :
    (imageArrowIso C).inv.left.left = inv C.hom.left.toImage := (rfl)

@[simp]
theorem imageArrowIso_inv_right :
    (imageArrowIso C).inv.right = 𝟙 C.right := (rfl)

/-- An isomorphism of the two image subschemes as arrows determines a unique
isomorphism of the given closed immersions with the same ambient map. -/
theorem existsUnique_arrowIso_of_image
    (e : Arrow.mk (A.hom.left.ker.subschemeι.asOver S) ≅
      Arrow.mk (B.hom.left.ker.subschemeι.asOver S)) :
    ∃! f : A ≅ B, f.hom.right.left = e.hom.right.left := by
  let f := imageArrowIso A ≪≫ e ≪≫ (imageArrowIso B).symm
  have hf : f.hom.right.left = e.hom.right.left := by
    change 𝟙 A.right.left ≫ e.hom.right.left ≫ 𝟙 B.right.left = _
    rw [Category.id_comp]
    exact Category.comp_id _
  exact ⟨f, hf, fun _ h ↦ Iso.ext (Arrow.right_left_injective (h.trans hf.symm))⟩

end AlgebraicGeometry.IsClosedImmersion

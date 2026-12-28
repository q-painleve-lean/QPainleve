/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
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
  have he : B.hom.left.ker = (A.hom.left ≫ g.hom).ker := by
    have h := congrArg (fun I : A.right.left.IdealSheafData ↦ I.comap g.inv)
      (hker.trans (A.hom.left.comap_ker_comp_of_isClosedImmersion g.hom).symm)
    simpa only [← comap_comp, Iso.inv_hom_id, comap_id] using h
  let d := lift B.hom.left (A.hom.left ≫ g.hom) he.le
  let : IsIso d := isIso_lift _ _ he
  have hd : d ≫ B.hom.left = A.hom.left ≫ g.hom := lift_fac _ _ _
  have hov : d ≫ B.left.hom = A.left.hom := by
    rw [← Over.w B.hom, ← Category.assoc, hd, Category.assoc, hover, Over.w A.hom]
  let e := Arrow.isoMk (Over.isoMk (asIso d) hov) (Over.isoMk g hover) (by ext1; exact hd)
  exact ⟨e, rfl, fun _ h ↦ Iso.ext (Arrow.right_left_injective h)⟩

private noncomputable def imageArrowIso (C : Arrow (Over S))
    [IsClosedImmersion C.hom.left] :
    C ≅ Arrow.mk (C.hom.left.ker.subschemeι.asOver S) := by
  let i := asIso C.hom.left.toImage
  exact Arrow.isoMk (Over.isoMk i (by
      change C.hom.left.toImage ≫ (C.hom.left.ker.subscheme ↘ S) = C.left.hom
      rw [over_eq_subschemeι_comp, ← Category.assoc, C.hom.left.toImage_imageι]
      exact Over.w C.hom))
      (Iso.refl _) (by ext1; exact C.hom.left.toImage_imageι.trans (Category.comp_id _).symm)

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

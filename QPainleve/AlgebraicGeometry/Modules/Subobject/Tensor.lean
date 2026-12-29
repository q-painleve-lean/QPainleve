/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Image
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic

/-! # Recomputing tensor twists of steps after base change -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Limits hiding pullback
open CategoryTheory.Subobject hiding pullback
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} (L : InvertibleSheaf Y) {M : Y.Modules} {T : Scheme.{u}} (g : T ⟶ Y)

open Functor.OplaxMonoidal

local notation "K" => InvertibleSheaf.pullback g

/-- The pullback comparison with the tensor product of the pulled module
and the pulled line, keeping the latter bundled. -/
def pullbackTensorLineIso :
    tensorRight L.obj ⋙ pullback g ≅ pullback g ⋙ tensorRight ((K).obj L).obj := by
  refine NatIso.ofComponents (fun N ↦ (Functor.Monoidal.μIso (pullback g) N L.obj).symm ≪≫
    (tensorLeft ((pullback g).obj N)).mapIso
      (eqToIso (InvertibleSheaf.pullback_obj_obj g L).symm)) ?_
  intro N P a
  change (pullback g).map (a ▷ L.obj) ≫ δ (pullback g) P L.obj ≫
      (pullback g).obj P ◁ eqToHom (InvertibleSheaf.pullback_obj_obj g L).symm =
    (δ (pullback g) N L.obj ≫
      (pullback g).obj N ◁ eqToHom (InvertibleSheaf.pullback_obj_obj g L).symm) ≫
        (pullback g).map a ▷ ((K).obj L).obj
  rw [← δ_natural_left_assoc, Category.assoc, whisker_exchange]

@[simp] theorem pullbackTensorLineIso_hom_app (N : Y.Modules) :
    (pullbackTensorLineIso L g).hom.app N = δ (pullback g) N L.obj ≫
      (pullback g).obj N ◁ eqToHom (InvertibleSheaf.pullback_obj_obj g L).symm := by rfl

/-- Pullback images of steps commute with line twist, even for
nonflat base change. -/
theorem pulled_tensor_line (U : Subobject M) :
    mapIsoToOrderIso ((pullbackTensorLineIso L g).app M)
      (pulled g (imageSubobject ((tensorRight L.obj).map U.arrow))) =
        imageSubobject ((tensorRight ((K).obj L).obj).map (pulled g U).arrow) := by
  rw [pulled_eq_imageSubobject, pulled_eq_imageSubobject,
    Functor.imageSubobject_map_imageSubobject_arrow,
    Functor.imageSubobject_map_imageSubobject_arrow]
  exact Subobject.map_imageSubobject_of_natIso (pullbackTensorLineIso L g) U.arrow

end AlgebraicGeometry.Scheme.Modules

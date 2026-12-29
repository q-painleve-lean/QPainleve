/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Image
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback

/-! # Recomputing tensor twists of steps after base change -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Limits hiding pullback
open CategoryTheory.Subobject hiding pullback
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} (L : InvertibleSheaf Y) {M : Y.Modules} {T : Scheme.{u}} (g : T ⟶ Y)

local notation "K" => InvertibleSheaf.pullback g

/-- Pullback images of steps commute with line twist, even for
nonflat base change. -/
theorem pulled_tensor_line (U : Subobject M) :
    mapIsoToOrderIso ((Functor.Monoidal.commTensorRight (pullback g) L.obj).symm.app M)
      (pulled g (imageSubobject ((tensorRight L.obj).map U.arrow))) =
        imageSubobject ((tensorRight ((K).obj L).obj).map (pulled g U).arrow) := by
  rw [pulled_eq_imageSubobject, pulled_eq_imageSubobject,
    Functor.imageSubobject_map_imageSubobject_arrow (tensorRight _)]
  exact Functor.imageSubobject_map_comp_of_iso
    (Functor.Monoidal.commTensorRight (pullback g) L.obj).symm U.arrow

end AlgebraicGeometry.Scheme.Modules

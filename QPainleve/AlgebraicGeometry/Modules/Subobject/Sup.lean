/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Image
import QPainleve.CategoryTheory.Subobject.Sup

/-! # Exhaustion and arbitrary pullbacks -/

public section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M : Y.Modules} {I : Type*} (g : T ⟶ Y)
    (P : I → Subobject M)

private theorem pulled_iSup_small [Small.{u} I] :
    pulled g (⨆ i, P i) = ⨆ i, pulled g (P i) := by
  let : HasCoproductsOfShape I Y.Modules := hasCoproductsOfShape_of_small _ _
  rw [pulled_eq_imageSubobject, Functor.imageSubobject_map_iSup_arrow]
  exact iSup_congr fun _ ↦ (pulled_eq_imageSubobject _ _).symm

/-- Pullback by images preserves arbitrary joins of subobjects. In particular,
exhaustion can be checked before passing to the new base. -/
@[simp] theorem pulled_iSup :
    pulled g (⨆ i, P i) = ⨆ i, pulled g (P i) := by
  simpa only [iSup_range' (fun p ↦ p) P, iSup_range' (pulled g) P] using
    pulled_iSup_small g (fun p : Set.range P ↦ p.val)

end AlgebraicGeometry.Scheme.Modules

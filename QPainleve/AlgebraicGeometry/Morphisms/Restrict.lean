/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-! # Openness and surjectivity of restrictions to scheme charts -/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {T S : Scheme.{u}} (g : T ⟶ S) {V : T.Opens} {U : S.Opens}

/-- Openness is inherited by restrictions to compatible charts. -/
theorem isOpenMap_resLE (hg : IsOpenMap g) (e : V ≤ g ⁻¹ᵁ U) :
    IsOpenMap (g.resLE U V e) := by
  rw [U.ι.isOpenEmbedding.isOpenMap_iff]
  change IsOpenMap (g.resLE U V e ≫ U.ι)
  rw [resLE_comp_ι]
  exact hg.comp V.ι.isOpenEmbedding.isOpenMap

/-- The restriction covers its target exactly when that target is the
image of the source chart. -/
theorem surjective_resLE_iff (e : V ≤ g ⁻¹ᵁ U) :
    Surjective (g.resLE U V e) ↔ g '' (V : Set T) = (U : Set S) := by
  have h : Set.MapsTo g (V : Set T) (U : Set S) := e
  have he : ⇑(g.resLE U V e) = h.restrict _ _ _ := by
    funext x
    exact Subtype.ext (g.coe_resLE_apply e x)
  rw [surjective_iff, he, Set.image_eq_iff_surjOn_mapsTo, and_iff_left h]
  exact h.restrict_surjective_iff

end AlgebraicGeometry.Scheme.Hom

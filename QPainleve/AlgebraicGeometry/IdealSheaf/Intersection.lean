/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-! # Scheme-theoretic intersections -/

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- The scheme-theoretic intersection is empty exactly when the restriction is empty. -/
theorem sup_eq_top_iff_comap_subschemeι_eq_top (I J : X.IdealSheafData) :
    I ⊔ J = ⊤ ↔ J.comap I.subschemeι = ⊤ := by
  conv_lhs => rw [sup_comm I J, ← I.ker_subschemeι, ← map_comap_of_isClosedImmersion]
  rw [eq_top_iff, eq_top_iff, le_map_iff_comap_le, comap_top]

/-- Testing whether an intersection is a section can be done on either subscheme. -/
theorem isIso_sup_iff_isIso_comap_subschemeι (I J : X.IdealSheafData)
    (S : Scheme.{u}) [X.Over S] :
    IsIso ((I ⊔ J).subscheme ↘ S) ↔ IsIso ((J.comap I.subschemeι).subscheme ↘ S) := by
  have he := J.map_comap_of_isClosedImmersion I.subschemeι
  rw [ker_subschemeι, sup_comm] at he
  let f := subschemeMap _ _ _ he.ge
  have : IsIso f := isIso_subschemeMap_of_map_eq he
  have h : f ≫ ((I ⊔ J).subscheme ↘ S) = (J.comap I.subschemeι).subscheme ↘ S := by
    rw [over_eq_subschemeι_comp, ← Category.assoc, subschemeMap_subschemeι,
      over_eq_subschemeι_comp, over_eq_subschemeι_comp, Category.assoc]
  rw [← h, isIso_comp_left_iff]

end AlgebraicGeometry.Scheme.IdealSheafData

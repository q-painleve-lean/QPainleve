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

/-- Pulling a closed subscheme back to another one and pushing it
forward again gives the scheme-theoretic intersection. -/
theorem map_comap_subschemeι (I J : X.IdealSheafData) :
    (J.comap I.subschemeι).map I.subschemeι = I ⊔ J := by
  rw [map_comap_of_isClosedImmersion, ker_subschemeι, sup_comm]

/-- Testing whether an intersection is a section can be done on either subscheme. -/
theorem isIso_sup_iff_isIso_comap_subschemeι (I J : X.IdealSheafData)
    (S : Scheme.{u}) [X.Over S] :
    IsIso ((I ⊔ J).subscheme ↘ S) ↔ IsIso ((J.comap I.subschemeι).subscheme ↘ S) := by
  have he := map_comap_subschemeι I J
  let f := subschemeMap _ _ _ he.ge
  have : IsIso f := isIso_subschemeMap_of_map_eq he
  have h : f ≫ ((I ⊔ J).subscheme ↘ S) = (J.comap I.subschemeι).subscheme ↘ S := by
    rw [over_eq_subschemeι_comp, ← Category.assoc, subschemeMap_subschemeι,
      over_eq_subschemeι_comp, over_eq_subschemeι_comp, Category.assoc]
  rw [← h]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ IsIso.of_isIso_comp_left f _⟩

end AlgebraicGeometry.Scheme.IdealSheafData

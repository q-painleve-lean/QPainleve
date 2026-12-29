/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Exact
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic

/-! # Sheaves vanishing at a point form a Serre class -/

public section

open CategoryTheory Limits
open scoped ZeroObject

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable (X : Scheme.{u}) (x : X)

/-- Modules with zero stalk at the specified point. -/
def stalkVanishing : ObjectProperty X.Modules := fun M ↦ x ∉ M.stalkSupport

theorem stalkVanishing_iff (M : X.Modules) :
    stalkVanishing X x M ↔ x ∉ M.stalkSupport := Iff.rfl

instance : (stalkVanishing X x).IsSerreClass where
  exists_zero := by
    refine ⟨0, isZero_zero _, ?_⟩
    rw [stalkVanishing_iff, mem_stalkSupport, not_nontrivial_iff_subsingleton]
    exact (isZero_iff_forall_subsingleton_stalk _).mp (isZero_zero _) _
  prop_of_mono f _ h := fun hx ↦ h (mem_stalkSupport.mpr
    (f.setOf_nontrivial_stalk_subset_of_mono (mem_stalkSupport.mp hx)))
  prop_of_epi f _ h := fun hx ↦ h (mem_stalkSupport.mpr
    (f.setOf_nontrivial_stalk_subset_of_epi (mem_stalkSupport.mp hx)))
  prop_X₂_of_shortExact hs h₁ h₃ := by
    rw [stalkVanishing_iff, stalkSupport_eq_union_of_shortExact hs]
    exact fun h ↦ h.elim h₁ h₃

end AlgebraicGeometry.Scheme.Modules

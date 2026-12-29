/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Basic
import TauCeti.Algebra.Homology.DerivedCategory.Homology.In

/-! # Cohomological truncations do not enlarge support -/

public section

open CategoryTheory DerivedCategory DerivedCategory.TStructure
open scoped ZeroObject

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] (K : DerivedCategory X.Modules)
    (n : ℤ)

private abbrev supportedIn (Z : Set X) : ObjectProperty X.Modules :=
  fun M ↦ M.stalkSupport ⊆ Z

private instance (Z : Set X) : (supportedIn Z).IsClosedUnderIsomorphisms where
  of_iso e h := by
    change _ ⊆ Z
    rw [← stalkSupport_eq_of_iso e]
    exact h

private instance (Z : Set X) : (supportedIn Z).ContainsZero where
  exists_zero := by
    refine ⟨0, Limits.isZero_zero _, ?_⟩
    change (0 : X.Modules).stalkSupport ⊆ Z
    rw [(stalkSupport_eq_empty_iff _).mpr (Limits.isZero_zero _)]
    exact Set.empty_subset _

private theorem cohomologySupport_subset_iff (Z : Set X) :
    cohomologySupport K ⊆ Z ↔ homologyIn (supportedIn Z) K := by
  rw [cohomologySupport_def, Set.iUnion_subset_iff, homologyIn_iff]

theorem _root_.DerivedCategory.cohomologySupport_truncLT_subset :
    cohomologySupport ((t.truncLT n).obj K) ⊆ cohomologySupport K := by
  apply (cohomologySupport_subset_iff _ _).mpr
  have h := (cohomologySupport_subset_iff K _).mp Set.Subset.rfl
  simpa only [Triangulated.TStructure.truncLE, sub_add_cancel] using
    homologyIn_truncLE_obj h (n - 1)

theorem _root_.DerivedCategory.cohomologySupport_truncGE_subset :
    cohomologySupport ((t.truncGE n).obj K) ⊆ cohomologySupport K :=
  (cohomologySupport_subset_iff _ _).mpr (homologyIn_truncGE_obj
    ((cohomologySupport_subset_iff K _).mp Set.Subset.rfl) n)

end AlgebraicGeometry.Scheme.Modules

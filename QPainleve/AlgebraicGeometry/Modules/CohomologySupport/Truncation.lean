/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Basic

/-! # Cohomological truncations do not enlarge support -/

public section

open CategoryTheory DerivedCategory DerivedCategory.TStructure

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] (K : DerivedCategory X.Modules)
    (n : ℤ)

theorem stalkSupport_homologyFunctor_subset :
    ((homologyFunctor X.Modules n).obj K).stalkSupport ⊆ cohomologySupport K := by
  rw [cohomologySupport_def]
  exact Set.subset_iUnion (fun j ↦ ((homologyFunctor _ j).obj K).stalkSupport) n

theorem cohomologySupport_truncLT_subset :
    cohomologySupport ((t.truncLT n).obj K) ⊆ cohomologySupport K := by
  rw [cohomologySupport_def]
  refine Set.iUnion_subset fun i ↦ ?_
  by_cases hi : i < n
  · have := isIso_homologyFunctor_map_truncLTι_app K hi
    rw [stalkSupport_eq_of_iso (asIso ((homologyFunctor _ i).map ((t.truncLTι n).app K)))]
    exact stalkSupport_homologyFunctor_subset K i
  have := t.isLE_truncLT_obj K n (n - 1)
  rw [(stalkSupport_eq_empty_iff _).mpr (isZero_of_isLE _ (n - 1) i (by lia))]
  exact Set.empty_subset _

theorem cohomologySupport_truncGE_subset :
    cohomologySupport ((t.truncGE n).obj K) ⊆ cohomologySupport K := by
  rw [cohomologySupport_def]
  refine Set.iUnion_subset fun i ↦ ?_
  by_cases hi : n ≤ i
  · have := isIso_homologyFunctor_map_truncGEπ_app K hi
    rw [stalkSupport_eq_of_iso (asIso ((homologyFunctor _ i).map ((t.truncGEπ n).app K))).symm]
    exact stalkSupport_homologyFunctor_subset K i
  rw [(stalkSupport_eq_empty_iff _).mpr (isZero_of_isGE _ n i (by lia))]
  exact Set.empty_subset _

end AlgebraicGeometry.Scheme.Modules

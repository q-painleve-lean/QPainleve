/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Equivalence
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Geometric
import TauCeti.Algebra.Homology.ModuleCat.KFlat.ExtendScalars.Comp

/-! # The single-degree property on geometric fibres -/

public section

open CategoryTheory TauCeti TauCeti.DerivedDeRham

universe u w

namespace DerivedCategory

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (K : DerivedCategory (ModuleCat.{u} R))

/-- The single-degree property for a perfect complex can be checked
over algebraically closed fields in every characteristic. -/
theorem singleDegreeProperty_iff_geometric (hK : IsPerfect R K) (j : ℤ) (r : ℕ) :
    singleDegreeProperty R j r K ↔
      ∀ (F : Type u) [Field F] [IsAlgClosed F] (g : R →+* F) (i : ℤ),
        K.fieldHomologyRank g i = if i = j then (r : Cardinal) else 0 := by
  refine ((singleDegreeProperty R j r).prop_iff_of_iso
    ((derivedExtendScalarsId R).app K)).symm.trans ?_
  rw [singleDegreeProperty_iff]
  exact K.exists_single_projective_iff_geometric (RingHom.id R) hK j r

end DerivedCategory

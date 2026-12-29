/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Equivalence
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Geometric
import TauCeti.Algebra.Homology.ModuleCat.KFlat.ExtendScalarsComp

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

/-- At rank one, the surviving module is invertible. -/
theorem singleDegreeProperty_one_iff (j : ℤ) :
    singleDegreeProperty R j 1 K ↔ ∃ L : ModuleCat.{u} R, Module.Invertible R L ∧
      Nonempty (K ≅ (singleFunctor _ j).obj L) := by
  simpa only [CommAlgCat.finiteProjectiveOfRank_one_iff] using singleDegreeProperty_iff R j 1 K

end DerivedCategory

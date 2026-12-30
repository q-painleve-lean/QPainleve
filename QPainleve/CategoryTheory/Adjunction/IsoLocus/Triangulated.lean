/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Adjunction.IsoLocus.Shift
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-! # Triangulated equivalences on the iso loci -/

public section

open CategoryTheory.Limits

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) (P : ObjectProperty C) (S : ObjectProperty D)
    (hL : P ≤ S.inverseImage L) (hR : S ≤ P.inverseImage R)
    (hu : P ≤ adj.unit.isoLocus) (hc : S ≤ adj.counit.isoLocus)

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [P.IsTriangulated] [S.IsTriangulated] [L.CommShift ℤ] [L.IsTriangulated]

instance instIsTriangulatedEquivalenceOfIsoLocus :
    (adj.equivalenceOfIsoLocus P S hL hR hu hc).IsTriangulated :=
  Equivalence.IsTriangulated.mk' _
    (S.isTriangulated_lift (P.ι ⋙ L) (fun X ↦ hL X.obj X.property))

end CategoryTheory.Adjunction

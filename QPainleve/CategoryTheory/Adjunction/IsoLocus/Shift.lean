/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Adjunction.IsoLocus
public import Mathlib.CategoryTheory.Shift.Adjunction
public import Mathlib.CategoryTheory.ObjectProperty.Shift

/-! # Shift compatibility of the equivalence on the iso loci -/

public noncomputable section

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) (P : ObjectProperty C) (S : ObjectProperty D)
    (hL : P ≤ S.inverseImage L) (hR : S ≤ P.inverseImage R)
    (hu : P ≤ adj.unit.isoLocus) (hc : S ≤ adj.counit.isoLocus)

local notation "E" => equivalenceOfIsoLocus adj P S hL hR hu hc

section

variable (A : Type*) [AddMonoid A] [HasShift C A] [HasShift D A]
    [P.IsStableUnderShift A] [S.IsStableUnderShift A] [L.CommShift A]

instance instCommShiftEquivalenceOfIsoLocusFunctor : (E).functor.CommShift A :=
  S.commShiftLift (P.ι ⋙ L) (fun X ↦ hL X.obj X.property)

end

variable (A : Type*) [AddGroup A] [HasShift C A] [HasShift D A]
    [P.IsStableUnderShift A] [S.IsStableUnderShift A] [L.CommShift A]

instance instCommShiftEquivalenceOfIsoLocusInverse : (E).inverse.CommShift A :=
  (E).commShiftInverse A

instance instCommShiftEquivalenceOfIsoLocus : (E).CommShift A :=
  (E).commShift_of_functor A

end CategoryTheory.Adjunction

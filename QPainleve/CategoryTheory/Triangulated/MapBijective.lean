/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.MapBijective.Basic

/-! # Comparing morphisms between two different thick subcategories -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (G : C ⥤ D) [G.CommShift ℤ] [G.IsTriangulated]

/-- Bijectivity on graded morphisms from generators of `P` to generators of `Q`
extends to their respective thick closures. No comparison for morphisms
in the reverse direction or within either class is required. -/
theorem map_bijective_of_triangEnvelope_of_triangEnvelope {P Q : ObjectProperty C}
    (h : ∀ X Y, P X → Q Y → ∀ n : ℤ, Function.Bijective (G.map : (X ⟶ Y⟦n⟧) → _))
    {X Y : C} (hX : P.triangEnvelope X) (hY : Q.triangEnvelope Y) :
    Function.Bijective (G.map : (X ⟶ Y) → _) := by
  have hP : P.triangEnvelope ≤ G.leftMapBijective (Q.shiftClosure ℤ) := by
    refine P.triangEnvelope_le_iff.mpr fun A hA ↦ leftMapBijective_iff.mpr ?_
    rintro _ ⟨B, n, e, hB⟩
    exact (G.map_bijective_iff_of_iso (Iso.refl A) e.symm).mpr (h A B hA hB n)
  have hQ : Q.triangEnvelope ≤ G.rightMapBijective P.triangEnvelope :=
    Q.triangEnvelope_le_iff.mpr fun B hB ↦ rightMapBijective_iff.mpr fun A hA ↦
      leftMapBijective_iff.mp (hP A hA) B (Q.le_shiftClosure B hB)
  exact rightMapBijective_iff.mp (hQ Y hY) X hX

end CategoryTheory.Functor

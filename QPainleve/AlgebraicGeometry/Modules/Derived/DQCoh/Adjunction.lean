/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.DQCoh.Generator.Basic
import QPainleve.CategoryTheory.Triangulated.Orthogonal.Adjunction

/-! # Vanishing of quasi-coherent values of a right adjoint -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated CategoryTheory.MonoidalCategory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Coherent

universe u v

namespace CategoryTheory.Adjunction

variable {X : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    [CompactSpace X] [QuasiSeparatedSpace X]

/-- A quasi-coherent value of a right adjoint vanishes exactly when the original
object is right orthogonal to the image of the perfect complexes. -/
theorem isZero_iff_rightOrthogonal_map_isPerfect {C : Type*} [Category* C] [HasZeroMorphisms C]
    {L : DerivedCategory X.Modules ⥤ C} {R : C ⥤ DerivedCategory X.Modules}
    (a : L ⊣ R) {K : C} (hK : DQCoh X (R.obj K)) :
    IsZero (R.obj K) ↔ ((isPerfect X).map L).rightOrthogonal K := by
  rw [a.rightOrthogonal_map]
  exact isZero_iff_rightOrthogonal_isPerfect hK

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

/-- A quasi-coherent value of a right adjoint vanishes precisely when the original
object is right orthogonal to the thick envelope of the images of perfect generators. -/
theorem isZero_iff_rightOrthogonal_of_triangEnvelope_eq_isPerfect
    {L : DerivedCategory X.Modules ⥤ C} {R : C ⥤ DerivedCategory X.Modules}
    (a : L ⊣ R) [R.CommShift ℤ] {ι : Type*}
    (B : ι → DerivedCategory X.Modules) (D : ι → C)
    (hB : (ofObj B).triangEnvelope = isPerfect X)
    (e : ∀ i, Nonempty (L.obj (B i) ≅ D i))
    {K : C} (hK : DQCoh X (R.obj K)) :
    IsZero (R.obj K) ↔ (ofObj D).triangEnvelope.rightOrthogonal K := by
  rw [isZero_iff_rightOrthogonal_isPerfect hK, ← hB]
  exact (a.rightOrthogonal_triangEnvelope_ofObj_iff B D e K).symm

end CategoryTheory.Adjunction

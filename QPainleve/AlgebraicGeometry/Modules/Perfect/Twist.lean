/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Twist.Basic
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
import QPainleve.AlgebraicGeometry.Modules.Derived.Twist.Restriction
import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.Basic

/-! # Preservation of perfection under line bundle twists -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated CategoryTheory.MonoidalCategory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] (L : InvertibleSheaf X)

/-- A twist by a line bundle preserves perfection on any scheme. -/
theorem isPerfect_derivedTensorRight {K : DerivedCategory X.Modules} (hK : isPerfect X K) :
    isPerfect X ((derivedTensorRight L).obj K) := by
  refine (isPerfect_iff _).mpr fun x ↦ ?_
  obtain ⟨U, hx, P, hP, ⟨e⟩⟩ := (isPerfect_iff K).mp hK x
  let := HasDerivedCategory.standard U.toScheme.Modules
  let M : InvertibleSheaf U.toScheme := ⟨L.obj.restrict U.ι, inferInstance⟩
  let E : FiniteLocallyFreeSheaf U.toScheme :=
    ⟨M.obj, U.toScheme.isInvertible_le_isFiniteLocallyFree _ M.property⟩
  let i := derivedTensorRightRestrictIso U.ι (L := L) (M := M) (Iso.refl _)
  exact ⟨U, hx, _, hP.map_tensorRight E,
    ⟨((tensorRight M.obj).mapDerivedCategoryFactors.app P).symm ≪≫
      (derivedTensorRight M).mapIso e ≪≫ (i.app K).symm⟩⟩

end AlgebraicGeometry.Scheme.Modules

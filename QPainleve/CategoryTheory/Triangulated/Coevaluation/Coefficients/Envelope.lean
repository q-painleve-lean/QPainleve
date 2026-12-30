/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Coefficients.Detection
public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Generator
public import TauCeti.CategoryTheory.Triangulated.Orthogonal.Basic

/-! # Coevaluation detects the local equivalences for a thick envelope -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open CategoryTheory.ObjectProperty

universe u v w

namespace CategoryTheory

variable {C : Type*} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {X Y : C} (k : Type u) [Field k] [Linear k C]
    [HasDerivedCategory.{w} (ModuleCat.{max u v} k)] (E : C) (d : ℤ)

/-- The coefficient map is invertible precisely when every test in the thick
envelope gives a bijection on morphisms. There is no finiteness hypothesis. -/
theorem isIso_coevaluationCoefficients_map_iff_isLocal (f : X ⟶ Y) :
    IsIso ((coevaluationCoefficients k E d).map f) ↔
      ObjectProperty.isLocal (singleton E).triangEnvelope f := by
  obtain ⟨B, u, v, hT⟩ := distinguished_cocone_triangle₁ f
  rw [isIso_coevaluationCoefficients_map_iff]
  exact (leftOrthogonal_obj₁_iff_bijective_precomp hT E).symm.trans
    ((singleton E).triangEnvelope.leftOrthogonal_obj₁_iff_isLocal hT)

/-- On the thick envelope of the test object the coefficients reflect isomorphisms. -/
theorem isIso_coevaluationCoefficients_map_iff_of_mem_triangEnvelope (f : X ⟶ Y)
    (hx : (singleton E).triangEnvelope X) (hy : (singleton E).triangEnvelope Y) :
    IsIso ((coevaluationCoefficients k E d).map f) ↔ IsIso f := by
  rw [isIso_coevaluationCoefficients_map_iff_isLocal,
    (singleton E).triangEnvelope.isLocal_iff_isIso _ hx hy]

end CategoryTheory

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.CounitResolution
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Adjunction

/-! # The direct image of the counit cone -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C]
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

variable [L.essImage.IsStableUnderShiftBy (-1 : ℤ)]

/-- The cone of the counit is killed by the right adjoint whenever the unit
is invertible at the direct image. -/
theorem mem_kernel_counitCone {X : D} (h : IsIso (a.unit.app (R.obj X))) :
    R.kernel (a.counitCone X) :=
  a.isZero_obj_obj₃_of_isIso_map (a.exists_distTriang_toCounitCone X).choose_spec
    (IsIso.of_isIso_fac_left (a.right_triangle_components X))

end CategoryTheory.Adjunction

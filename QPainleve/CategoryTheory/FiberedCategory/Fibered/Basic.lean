/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.FiberedCategory.Fibered.Basic

/-!
# Surjectivity of prefibrations
-/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] (p : C ⥤ D)

/-- An essentially surjective prefibration is surjective on objects. -/
theorem IsPreFibered.surjective_obj [p.IsPreFibered] [p.EssSurj] :
    Function.Surjective p.obj := by
  intro B
  obtain ⟨Y, y, hy⟩ := IsPreFibered.exists_isCartesian' (p := p) (p.objObjPreimageIso B).inv
  exact ⟨Y, IsHomLift.domain_eq p (p.objObjPreimageIso B).inv y⟩

end CategoryTheory.Functor

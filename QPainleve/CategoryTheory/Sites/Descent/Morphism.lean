/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData

/-! # Descent of morphisms on the members of a family -/

public section

open CategoryTheory Bicategory Opposite

namespace CategoryTheory.Pseudofunctor

variable {C : Type*} [Category* C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    {J : Type*} {Y : C} {T : J → C} (f : ∀ i, T i ⟶ Y)
    {M N : F.obj (.mk (op Y))}

/-- Descent is bijective on a hom set exactly when each descent morphism
has a unique global lift on the components. -/
theorem bijective_toDescentData_map_iff_existsUnique :
    Function.Bijective ((F.toDescentData f).map : (M ⟶ N) → _) ↔
      ∀ a : (F.toDescentData f).obj M ⟶ (F.toDescentData f).obj N,
        ∃! b : M ⟶ N, ∀ i, (F.map (f i).op.toLoc).toFunctor.map b = a.hom i := by
  rw [Function.bijective_iff_existsUnique]
  exact forall_congr' fun a ↦ existsUnique_congr fun _ ↦
    ⟨fun h i ↦ congrArg (fun z ↦ z.hom i) h, fun h ↦ DescentData.hom_ext h⟩

end CategoryTheory.Pseudofunctor

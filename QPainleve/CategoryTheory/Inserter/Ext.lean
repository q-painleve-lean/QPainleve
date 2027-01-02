/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Inserter.Basic

/-! # Equality in full subcategories of an inserter -/

public section

namespace CategoryTheory.Inserter

variable {C D : Type*} [Category* C] [Category* D] {L R : C ⥤ D}
    {P : ObjectProperty (Inserter L R)} {E F : P.FullSubcategory}

/-- Over an equality of underlying objects, two objects of a full subcategory
of an inserter agree exactly when their structure arrows agree after transport. -/
theorem eq_iff_hom_eq (h : E.obj.obj = F.obj.obj) :
    E = F ↔ E.obj.hom = eqToHom (congrArg L.obj h) ≫ F.obj.hom ≫
      eqToHom (congrArg R.obj h.symm) := by
  constructor
  · rintro rfl
    simp
  · rcases E with ⟨@⟨V, a⟩, ha⟩
    rcases F with ⟨@⟨W, b⟩, hb⟩
    change V = W at h
    subst W
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rintro rfl
    rfl

end CategoryTheory.Inserter

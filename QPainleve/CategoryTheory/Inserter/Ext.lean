/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Inserter.Basic

/-! # Equality of objects in an inserter -/

public section

namespace CategoryTheory.Inserter

variable {C D : Type*} [Category* C] [Category* D] {L R : C ⥤ D} {E F : Inserter L R}

/-- Over an equality of underlying objects, two objects of an inserter agree
exactly when their structure arrows agree after transport. -/
theorem eq_iff_hom_eq (h : E.obj = F.obj) :
    E = F ↔ E.hom = eqToHom (congrArg L.obj h) ≫ F.hom ≫
      eqToHom (congrArg R.obj h.symm) := by
  constructor
  · rintro rfl
    simp
  · rcases E with @⟨V, a⟩
    rcases F with @⟨W, b⟩
    change V = W at h
    subst W
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rintro rfl
    rfl

/-- The underlying morphism of an `eqToHom` in an inserter is the corresponding
`eqToHom` between the underlying objects. -/
@[simp] theorem eqToHom_hom (h : E = F) :
    (eqToHom h).hom = eqToHom (congrArg Inserter.obj h) := by
  subst h
  rfl

end CategoryTheory.Inserter

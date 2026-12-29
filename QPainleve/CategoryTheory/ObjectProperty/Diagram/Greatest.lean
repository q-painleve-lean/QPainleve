/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.ObjectProperty.Diagram.Intersection

/-!
# Maximal subobjects from cartesian squares

A vertex need not be terminal. It suffices that at each vertex there is
one arrow into the chosen vertex along which the subdiagram is cartesian.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.ObjectProperty

variable {J A : Type*} [Category* J] [Category* A] [HasPullbacks A]
    {P : ObjectProperty (J ⥤ A)} [P.ι.PreservesMonomorphisms]
    {X Y : P.FullSubcategory} (f : Y ⟶ X) [Mono f] {w j : J}

/-- A cartesian square computes the value of the subobject at its source. -/
theorem vertexSubobject_mk_eq_pullback (a : j ⟶ w)
    (h : IsPullback (Y.obj.map a) (f.hom.app j) (f.hom.app w) (X.obj.map a)) :
    X.vertexSubobject j (Subobject.mk f) =
      (Subobject.pullback (X.obj.map a)).obj (X.vertexSubobject w (Subobject.mk f)) := by
  have : Mono f.hom := P.ι.map_mono f
  rw [vertexSubobject_mk, vertexSubobject_mk]
  exact (Subobject.pullback_obj_mk h).symm

/-- Containment in a cartesian subdiagram can be checked at a single vertex. -/
theorem le_mk_iff_vertexSubobject_le
    (h : ∀ k, ∃ a : k ⟶ w, IsPullback (Y.obj.map a) (f.hom.app k) (f.hom.app w) (X.obj.map a))
    (S : Subobject X) :
    S ≤ Subobject.mk f ↔ X.vertexSubobject w S ≤ X.vertexSubobject w (Subobject.mk f) := by
  refine ⟨fun hs ↦ (X.vertexSubobject w).monotone hs, fun hs ↦ ?_⟩
  rw [le_iff_vertexSubobject_le]
  intro k
  obtain ⟨a, ha⟩ := h k
  rw [vertexSubobject_mk_eq_pullback f a ha]
  exact (vertexSubobject_le_pullback S a).trans ((Subobject.pullback _).monotone hs)

end CategoryTheory.ObjectProperty

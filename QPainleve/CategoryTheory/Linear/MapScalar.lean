/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Basic

/-! # Transport of scalar relations along natural isomorphisms -/

public section

namespace CategoryTheory.Functor

/-- A scalar relation between images of two morphisms is independent of
the choice of naturally isomorphic functor. Only the target needs to be linear. -/
theorem smul_map_eq_map_iff_of_iso {C D : Type*} [Category* C] [Category* D] [Preadditive D]
    {T : Type*} [Semiring T] [Linear T D] {P Q : C ⥤ D}
    (e : P ≅ Q) {X Y : C} (a : T) (f g : X ⟶ Y) :
    a • P.map f = P.map g ↔ a • Q.map f = Q.map g := by
  rw [← cancel_mono (e.hom.app Y), Linear.smul_comp, e.hom.naturality, e.hom.naturality,
    ← Linear.comp_smul, cancel_epi]

end CategoryTheory.Functor

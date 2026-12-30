/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! # The pullback and pushforward adjunction along the identity -/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

/-- The counit for the identity morphism first removes the pullback and then
the pushforward along the identity. -/
@[reassoc]
theorem pullbackId_comp_pushforwardId {X : Scheme.{u}} (M : X.Modules) :
    (pullbackId X).hom.app ((pushforward (𝟙 X)).obj M) ≫ (pushforwardId X).hom.app M =
      (pullbackPushforwardAdjunction (𝟙 X)).counit.app M := by
  have hc := conjugateEquiv_counit Adjunction.id (pullbackPushforwardAdjunction (𝟙 X))
    (pullbackId X).hom M
  rw [conjugateEquiv_pullbackId_hom] at hc
  simp only [Adjunction.id_counit, NatTrans.id_app, Functor.id_obj, Functor.comp_obj,
    Category.comp_id] at hc
  rw [← Functor.id_map ((pushforwardId X).hom.app M), ← (pullbackId X).hom.naturality]
  simp only [Functor.id_obj, ← hc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

end AlgebraicGeometry.Scheme.Modules

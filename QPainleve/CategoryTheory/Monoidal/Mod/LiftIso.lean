/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Basic

/-! # Lifting natural isomorphisms to internal modules -/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Mod

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory D]
    {B : D} [MonObj B] {P Q : C ⥤ Mod D B}
    (i : P ⋙ Mod.forget B ≅ Q ⋙ Mod.forget B)
    (h : ∀ M, ModObj.smul (M := B) (X := (P.obj M).X) ≫ i.hom.app M =
      B ◁ i.hom.app M ≫ ModObj.smul (M := B) (X := (Q.obj M).X))

/-- Lift an isomorphism between the underlying functors when each component respects
the module actions. -/
def liftIso : P ≅ Q :=
  NatIso.ofComponents (fun M ↦ Mod.mkIso (i.app M) (h M))
    (fun f ↦ hom_ext _ _ (by
      erw [comp_hom, comp_hom, mkIso_hom_hom, mkIso_hom_hom]
      exact i.hom.naturality f))

/-- The forward components are the original underlying maps. -/
@[simp] theorem liftIso_hom_app_hom (M : C) :
    ((liftIso i h).hom.app M).hom = i.hom.app M := by
  simp only [liftIso, NatIso.ofComponents_hom_app]
  erw [mkIso_hom_hom]
  rfl

/-- The inverse components are the original inverse maps. -/
@[simp] theorem liftIso_inv_app_hom (M : C) :
    ((liftIso i h).inv.app M).hom = i.inv.app M := by
  simp only [liftIso, NatIso.ofComponents_inv_app]
  erw [mkIso_inv_hom]
  rfl

end CategoryTheory.Mod

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Sections

/-!
# Pullback of sections

The equivalence between global sections of a sheaf of modules and morphisms from
the structure sheaf commutes with pullback. The counit recovers a section over
an inverse image open from its pullback as a section of the pushforward.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules in
/-- Evaluation on the pullback of a section of the pushforward recovers the original section. -/
@[simp]
theorem counit_app_pullbackSections {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules)
    (U : Y.Opens) (s : Γ(M, f ⁻¹ᵁ U)) :
    dsimp% only [Functor.comp_obj, Functor.id_obj, pushforward_obj_obj]
      (((pullbackPushforwardAdjunction f).counit.app M).app (f ⁻¹ᵁ U)
        (f.pullbackSections ((pushforward f).obj M) U s)) = s := by
  have h := pullbackPushforwardAdjunction_homEquiv_app_apply f
    ((pullbackPushforwardAdjunction f).counit.app M) U s
  rw [Adjunction.homEquiv_unit, Adjunction.right_triangle_components] at h
  exact h.symm

/-- Pulling back the morphism of a global section gives the morphism of its pullback. -/
theorem unitHomEquivTop_pullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M : Y.Modules} (s : 𝟙_ Y.Modules ⟶ M) :
    ((Modules.pullback f).obj M).unitHomEquivTop
        ((Modules.pullbackObjUnitIso f).inv ≫ (Modules.pullback f).map s) =
      f.pullbackSections M ⊤ (M.unitHomEquivTop s) :=
  ((Equiv.symm_apply_eq _).mp ((Modules.unitHomEquivTop_symm_pullbackSections f M _).trans
    (congrArg (fun t ↦ (Modules.pullbackObjUnitIso f).inv ≫ (Modules.pullback f).map t)
      (M.unitHomEquivTop.symm_apply_apply s)))).symm

end AlgebraicGeometry.Scheme.Hom

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Germ
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import Mathlib.Topology.Sheaves.Abelian

/-! # Exactness and colimits for the linear stalk functor -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace SheafOfModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (x : X)

local notation "F" => stalkFunctor R x

/-- Linear stalks have the underlying abelian stalk functor. -/
theorem stalkFunctor_comp_forget₂ : F ⋙ forget₂ _ AddCommGrpCat.{u} =
    toSheaf.{u} (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
      TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro A B f
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  ext t
  exact congrFun (PresheafOfModules.coe_stalkMapCommRing (S := R.obj) x f.val) t

instance preservesFiniteLimits_stalkFunctor : PreservesFiniteLimits (stalkFunctor R x) := by
  have : PreservesFiniteLimits (F ⋙ forget₂ _ AddCommGrpCat.{u}) := by
    rw [stalkFunctor_comp_forget₂]
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves (F) (forget₂ _ AddCommGrpCat.{u})

instance preservesColimitsOfShape_stalkFunctor {J : Type*} [Category* J]
    [HasColimitsOfShape J AddCommGrpCat.{u}] :
    PreservesColimitsOfShape J (stalkFunctor R x) := by
  have : PreservesColimitsOfShape J (F ⋙ forget₂ _ AddCommGrpCat.{u}) := by
    rw [stalkFunctor_comp_forget₂]
    infer_instance
  exact preservesColimitsOfShape_of_reflects_of_preserves (F) (forget₂ _ AddCommGrpCat.{u})

end SheafOfModules

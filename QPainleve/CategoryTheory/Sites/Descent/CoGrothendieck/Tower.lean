/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.FiberedCategory.CoGrothendieck.Tower
public import QPainleve.CategoryTheory.FiberedCategory.CoGrothendieck.Section
public import QPainleve.CategoryTheory.Sites.Descent.TwoFiberProduct.Over
import QPainleve.CategoryTheory.FiberedCategory.CoGrothendieck.ULift
import QPainleve.CategoryTheory.FiberedCategory.Tower.Point

/-! # Effective descent in an iterated Grothendieck construction

We test the total family on each slice at the pullback section of the given
parameter. The corresponding 2-fibre product is equivalent to the original
category of data reindexed along that section. Only the parameter family
must be groupoid-valued.
-/

public section

namespace CategoryTheory.Pseudofunctor.CoGrothendieck

open Opposite Bicategory CategoryTheory.Functor Fiber StrongTrans

universe u v w z a b

variable {S : Type u} [Category.{v} S]

variable (A : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{max v w b, max u z a v w b})
    (G : LocallyDiscrete (∫ᶜ A)ᵒᵖ ⥤ᵖ Cat.{b, a})
    {J : GrothendieckTopology S}

/-- Descent for the total family follows from descent for parameters
and for the data along the pullback section of every parameter. -/
theorem isStack_totalFamily [A.IsStack J] [∀ U : S, IsGroupoid (A.obj ⟨op U⟩)]
    (h : ∀ {U : S} (x : A.obj ⟨op U⟩),
      ((pullbackSection A x).op.toPseudofunctor.comp G).IsStack (J.over U)) :
    (totalFamily A G).IsStack J := by
  have : (cleavage A).pseudofunctor.IsStack J :=
    (isStack_iff_isStack_pseudofunctor.{v, max w b, u, max z a v w b} (cleavage A) J).mp
      inferInstance
  let η := (cleavage G).towerStrongTrans (cleavage A)
  apply η.isStack_of_pointwise_lifts_over.{u, v, max v w b, max u z a}
  rintro U ⟨⟨V, x⟩, hx⟩
  change V = U at hx
  subst V
  let T := pullbackSection A x
  have hT : ∀ ⦃X Y : Over U⦄ (f : X ⟶ Y),
      (forget A).IsCartesian ((forget A).map (T.map f)) (T.map f) := by
    intro X Y f
    infer_instance
  refine ⟨_, (cleavage A).point T hT, ?_, ?_⟩
  · refine ⟨default, ⟨?_⟩⟩
    exact ((cleavage A).pullbackId U).app (Fiber.mk (p := forget A) (a := ⟨U, x⟩) rfl)
  · let β := (cleavage G).towerPointComparison.{max u z a, max v w b}
      (cleavage A) T hT
    exact (isStack_iff_of_isEquivalence β
      (fun V ↦ inferInstanceAs ((β.app ⟨op V⟩).toFunctor.IsEquivalence))).mp
      ((isStack_comp_pseudofunctor_iff G (cleavage G) T _).mpr (h x))

end CategoryTheory.Pseudofunctor.CoGrothendieck

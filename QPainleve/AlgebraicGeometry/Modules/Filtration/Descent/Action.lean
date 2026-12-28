/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Descent

/-!
# Detecting action conditions on covering families

All pullbacks of subobjects here are images. The covering arrows do
not individually have to be flat.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Limits hiding pullback
open CategoryTheory.Functor.LaxMonoidal
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {Y : Scheme.{u}} {J : Type*} {T : J → Scheme.{u}}
    (f : ∀ j, T j ⟶ Y) (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)

include hf

namespace Filtration.Action

variable {A : Y.Modules} [MonObj A] (W : Mod Y.Modules A)

/-- A family takes a step onto another step exactly when its pullbacks do. -/
theorem actionImage_iff_pulled {L : Y.Modules} (i : L ⟶ A) (U V : Subobject W.X) :
    actionImage W i U = V ↔ ∀ j, actionImage (((pullback (f j)).mapMod A).obj W)
      ((pullback (f j)).map i) (pulled (f j) U) = pulled (f j) V := by
  simp only [actionImage_map]
  simp only [pulled_eq_imageSubobject]
  exact ⟨fun h j ↦ by rw [h], eq_of_pulled_eq f hf⟩

/-- Scalar action on a subquotient is detected by the images of both steps. -/
theorem scalar_iff_pulled (c : 𝟙_ Y.Modules ⟶ A) (r : Γ(Y, ⊤)) (U V : Subobject W.X) :
    V.Factors (U.arrow ≫ (operator W c - W.X.globalSectionsSmul r)) ↔
      ∀ j, (pulled (f j) V).Factors ((pulled (f j) U).arrow ≫
        (operator (((pullback (f j)).mapMod A).obj W)
          (ε (pullback (f j)) ≫ (pullback (f j)).map c) -
          (((pullback (f j)).mapMod A).obj W).X.globalSectionsSmul ((f j).appTop r))) := by
  rw [factors_iff_pulled f hf]
  simp only [Functor.map_sub, pullback_map_globalSectionsSmul, operator_map]
  rfl

end Filtration.Action

end AlgebraicGeometry.Scheme.Modules

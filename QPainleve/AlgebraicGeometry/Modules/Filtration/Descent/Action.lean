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

/-- A map carries one subobject into another exactly when it does so on
the images over a cover. -/
theorem factors_iff_pulled {M N : Y.Modules} {U : Subobject M} {V : Subobject N} (a : M ⟶ N) :
    V.Factors (U.arrow ≫ a) ↔
      ∀ j, (pulled (f j) V).Factors ((pulled (f j) U).arrow ≫ (pullback (f j)).map a) := by
  refine ⟨fun h j ↦ pulled_factors (f j) h, fun h ↦ ?_⟩
  rw [← imageSubobject_le_iff_factors, ← Subobject.exists_eq_imageSubobject]
  apply le_of_pulled_le f hf
  intro j
  rw [← pulled_eq_imageSubobject, ← pulled_eq_imageSubobject, pulled_exists,
    Subobject.exists_eq_imageSubobject, imageSubobject_le_iff_factors]
  exact h j

/-- Equality after transport by an isomorphism can be tested locally. -/
theorem mapIso_iff_pulled {M N : Y.Modules} (e : M ≅ N)
    (U : Subobject M) (V : Subobject N) :
    Subobject.mapIsoToOrderIso e U = V ↔ ∀ j,
      Subobject.mapIsoToOrderIso ((pullback (f j)).mapIso e) (pulled (f j) U) =
        pulled (f j) V := by
  simp only [← pulled_mapIso]
  simp only [pulled_eq_imageSubobject]
  exact ⟨fun h j ↦ by rw [h], eq_of_pulled_eq f hf⟩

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

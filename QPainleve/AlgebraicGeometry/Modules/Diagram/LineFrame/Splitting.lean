/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Diagram.LineFrame
public import QPainleve.CategoryTheory.Bicategory.Functor.PointwiseProd

/-! # Splitting a family by tensoring its framed objects with lines -/

public noncomputable section

open CategoryTheory Bicategory MonoidalCategory TauCeti.AlgebraicGeometry TauCeti.Stack
open scoped Pseudofunctor.StrongTrans CategoryTheory.Obj

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {J : Type*} [Category* J] {X : J ⥤ Scheme.{u}}
    {F : LocallyDiscrete Jᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (L : F ⟶ (linesOn X).fullsubcategory.core)

namespace lineFrames

open Pseudofunctor

local notation "E" => lineFrames L
local notation "𝓛" => Pseudofunctor.core (Pseudofunctor.ObjectProperty.fullsubcategory (linesOn X))
local notation "U" i:arg => CategoryTheory.Functor.obj
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app (unitLine X) i)) default

variable (A : pointwiseProd F (linesOn X).fullsubcategory.core ⟶ F)

/-- Forget the frame and act by the specified line. -/
abbrev act : pointwiseProd (E) (𝓛) ⟶ F :=
  pointwiseProd.map (forget L) (𝟙 (𝓛)) ≫ A

local notation "T" => act L A

/-- Apply the action to the underlying object and the second component. -/
theorem act_app_toFunctor (i : LocallyDiscrete Jᵒᵖ) :
    ((T).app i).toFunctor =
      ((forget L).app i).toFunctor.prod (𝟭 ((𝓛).obj i)) ⋙ (A.app i).toFunctor := by rfl

/-- The factorization through the usual category of frames in one fibre. -/
theorem act_app_toFunctor_eq_comp (i : LocallyDiscrete Jᵒᵖ) :
    ((T).app i).toFunctor =
      (fiberEquivalence L i).functor.prod (𝟭 ((𝓛).obj i)) ⋙
        (CostructuredArrow.proj (L.app i).toFunctor (U i)).prod (𝟭 ((𝓛).obj i)) ⋙
          (A.app i).toFunctor := by rfl

/-- To split the whole family it suffices to split each fibre using the
given action on ordinary frames. -/
@[expose] def equivalence (h : ∀ i : LocallyDiscrete Jᵒᵖ,
    ((CostructuredArrow.proj (L.app i).toFunctor (U i)).prod (𝟭 ((𝓛).obj i)) ⋙
      (A.app i).toFunctor).IsEquivalence) :
    Bicategory.Equivalence (pointwiseProd (E) (𝓛)) F := by
  have : ∀ i, ((T).app i).toFunctor.IsEquivalence := by
    intro i
    rw [act_app_toFunctor_eq_comp]
    let e := (fiberEquivalence L i).prod (CategoryTheory.Equivalence.refl (C := ((𝓛).obj i)))
    have := h i
    exact CategoryTheory.Functor.isEquivalence_trans e.functor _
  exact (T).equivalenceOfIsEquivalence

@[simp] theorem equivalence_hom (h : ∀ i : LocallyDiscrete Jᵒᵖ,
    ((CostructuredArrow.proj (L.app i).toFunctor (U i)).prod (𝟭 ((𝓛).obj i)) ⋙
      (A.app i).toFunctor).IsEquivalence) :
    (equivalence L A h).hom = T := by rfl

end lineFrames

end AlgebraicGeometry.Scheme.Modules

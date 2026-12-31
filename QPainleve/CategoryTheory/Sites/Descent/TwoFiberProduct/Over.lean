/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Sites.Descent.TwoFiberProduct.Detection
public import TauCeti.CategoryTheory.Sites.Descent.Over

/-! # Testing the stack condition with parameters on slices -/

public section

open CategoryTheory Bicategory Limits Opposite TauCeti.Stack

universe u v w z

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]
    {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max z w}} (η : F ⟶ G)
    {J : GrothendieckTopology C}

/-- A parameter space for a single base object only needs to be defined on
the slice of the object. No subcanonical hypothesis is needed. -/
theorem isStack_of_pointwise_lifts_over [G.IsStack J] [∀ U : C, IsGroupoid (G.obj (.mk (op U)))]
    (h : ∀ (U : C) (x : G.obj (.mk (op U))),
      ∃ (T : LocallyDiscrete (Over U)ᵒᵖ ⥤ᵖ Cat.{w, max z w}) (γ : T ⟶ G.over U),
        (γ.app (.mk (op (Over.mk (𝟙 U))))).toFunctor.essImage x ∧
        (twoFiberProduct γ ((Over.forget U).op.toPseudofunctor.whiskerLeft η)).IsStack
          (J.over U)) : F.IsStack J := by
  apply IsStack.of_isStackFor
  intro U R hR
  let V := Over.mk (𝟙 U)
  let Y : R.arrows.category → Over U := fun i ↦ Over.mk i.obj.hom
  let f : ∀ i, Y i ⟶ V := fun i ↦ Over.homMk i.obj.hom
  have hf : Sieve.ofArrows Y f ∈ (J.over U) V := by
    rw [GrothendieckTopology.mem_over_iff]
    change Sieve.functorPushforward (Over.forget U) (Sieve.ofArrows Y f) ∈ J U
    rw [Sieve.functorPushforward_ofArrows]
    exact J.superset_covering (fun W g hg ↦
      Sieve.ofArrows_mk _ _ (R.arrows.categoryMk g hg)) hR
  let β := (Over.forget U).op.toPseudofunctor.whiskerLeft η
  have : IsGroupoid ((G.over U).obj (.mk (op V))) :=
    inferInstanceAs (IsGroupoid (G.obj (.mk (op U))))
  have := (G.over U).isEquivalence_toDescentData f hf
  have hF : ((F.over U).toDescentData f).IsEquivalence := by
    apply twoFiberProduct.isEquivalence_toDescentData_of_pointwise_lifts (β := β)
    intro x
    obtain ⟨T, γ, hy, hT⟩ := h U x
    exact ⟨T, γ, hy, (twoFiberProduct γ β).isEquivalence_toDescentData f hf⟩
  have hD : ((F.over U).toDescentData f ⋙ DescentData.overFunctor F f).IsEquivalence :=
    (((F.over U).toDescentData f).asEquivalence.trans
      (DescentData.overEquivalence F f)).isEquivalence_functor
  rw [isStackFor_iff]
  exact (CategoryTheory.Functor.isEquivalence_iff_of_iso
    (DescentData.toDescentDataCompOverFunctorIso F f)).mp hD

end CategoryTheory.Pseudofunctor.StrongTrans

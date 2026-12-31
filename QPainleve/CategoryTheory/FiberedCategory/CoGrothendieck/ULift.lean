/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
public import TauCeti.CategoryTheory.Sites.Descent.ULift
public import QPainleve.CategoryTheory.FiberedCategory.CoGrothendieck.Cleavage
import QPainleve.CategoryTheory.Sites.Descent.ULift.Precomposition

/-! # The Grothendieck construction with smaller fibres

When the categories parametrized by the base are small relative to it,
passing from the original pseudofunctor to the fibres of its Grothendieck
construction changes universes. We compare after lifting the original fibres.
-/

public noncomputable section

namespace CategoryTheory.Pseudofunctor.CoGrothendieck

open Opposite Bicategory CategoryTheory.Functor Fiber StrongTrans

universe b a u v w z

variable {S : Type u} [Category.{v} S] (G : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{w, z})

/-- Forget the lifts on objects and vertical morphisms. The object part
must compute for the formula on base morphisms. -/
@[expose] def uliftDown :
    basedCategory (G.ulift.{b, a}) ⥤ᵇ basedCategory G where
  obj x := ⟨x.base, (ulift.equivalence.{b, a} G _).inverse.obj x.fiber⟩
  map f := ⟨f.base, (ulift.equivalence.{b, a} G _).inverse.map f.fiber⟩
  map_id x := by
    refine Hom.ext _ _ rfl ?_
    erw [eqToHom_refl, Category.comp_id, categoryStruct_id_fiber,
      ulift_mapId_inv_toNatTrans_app]
    rfl
  map_comp f g := by
    refine Hom.ext _ _ rfl ?_
    erw [eqToHom_refl, Category.comp_id, categoryStruct_comp_fiber,
      ← mapComp'_eq_mapComp, ulift_mapComp'_inv_toNatTrans_app, mapComp'_eq_mapComp]
    rfl
  w := rfl

@[simp] theorem uliftDown_map_base {X Y : ∫ᶜ G.ulift.{b, a}} (f : X ⟶ Y) :
    ((uliftDown.{b, a} G).map f).base = f.base := by rfl

@[simp] theorem uliftDown_map_fiber {X Y : ∫ᶜ G.ulift.{b, a}} (f : X ⟶ Y) :
    ((uliftDown.{b, a} G).map f).fiber =
      (ulift.equivalence.{b, a} G _).inverse.map f.fiber := by rfl

instance : (uliftDown.{b, a} G).IsCartesian where
  isCartesian_map {R U a b} f φ hφ := by
    subst_hom_lift (forget G.ulift.{b, a}) f φ
    have : (forget G.ulift.{b, a}).IsCartesian φ.base φ := hφ
    have := isIso_fiber_of_isStronglyCartesian φ
    have h : IsIso ((uliftDown.{b, a} G).map φ).fiber :=
      (ulift.equivalence.{b, a} G _).inverse.map_isIso φ.fiber
    have := isStronglyCartesian_of_isIso_fiber ((uliftDown.{b, a} G).map φ)
    exact inferInstanceAs ((forget G).IsCartesian ((uliftDown.{b, a} G).map φ).base
      ((uliftDown.{b, a} G).map φ))

@[simp] theorem uliftDown_obj (X : ∫ᶜ G.ulift.{b, a}) :
    (uliftDown.{b, a} G).obj X =
      ⟨X.base, (ulift.equivalence.{b, a} G _).inverse.obj X.fiber⟩ := by rfl

/-- On each fibre, forgetting the lifts realizes the inverse equivalence
of the universe change. -/
theorem inducedFunctor_comp_uliftDown (U : S) :
    Fiber.inducedFunctor (comp_const G.ulift.{b, a} U) ⋙ (uliftDown.{b, a} G).fiberFunctor U =
      (ulift.equivalence.{b, a} G ⟨op U⟩).inverse ⋙ Fiber.inducedFunctor (comp_const G U) := by
  refine Functor.ext (fun x ↦ rfl) ?_
  intro x y f
  apply Fiber.hom_ext
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine Hom.ext _ _ rfl ?_
  erw [eqToHom_refl, Category.comp_id]
  change ((ulift.equivalence.{b, a} G _).inverse.map
    (f ≫ (G.ulift.{b, a}.mapId _).inv.toNatTrans.app y)) = _
  rw [ulift_mapId_inv_toNatTrans_app]
  rfl

instance (U : S) : ((uliftDown.{b, a} G).fiberFunctor U).IsEquivalence := by
  have : (Fiber.inducedFunctor (comp_const G.ulift.{b, a} U) ⋙
      (uliftDown.{b, a} G).fiberFunctor U).IsEquivalence := by
    rw [inducedFunctor_comp_uliftDown]
    exact ((ulift.equivalence.{b, a} G ⟨op U⟩).symm.trans
      (Fiber.inducedFunctor (comp_const G U)).asEquivalence).isEquivalence_functor
  exact Functor.isEquivalence_of_comp_left (Fiber.inducedFunctor
    (comp_const G.ulift.{b, a} U)) _

/-- After lifting to the size of the base, the original pseudofunctor
compares with any cleavage of its Grothendieck construction. -/
-- Expose the components to identify the endpoints of the transition maps.
@[expose] def uliftToPseudofunctor (L : (forget G).Cleavage) :
    G.ulift.{v, u} ⟶ L.pseudofunctor :=
  toPseudofunctorStrongTrans.{v, w, u, z} (cleavage G.ulift.{v, u}) ≫
    (uliftDown.{v, u} G).pseudofunctorStrongTrans (cleavage G.ulift.{v, u}) L

@[simp] theorem uliftToPseudofunctor_app (L : (forget G).Cleavage) (X : LocallyDiscrete Sᵒᵖ) :
    ((uliftToPseudofunctor G L).app X).toFunctor =
      (ulift.equivalence.{v, u} G X).inverse ⋙ Fiber.inducedFunctor (comp_const G X.as.unop) := by
  unfold uliftToPseudofunctor
  erw [StrongTrans.comp_app, Cat.Hom.comp_toFunctor, toPseudofunctorStrongTrans_app,
    (uliftDown.{v, u} G).pseudofunctorStrongTrans_app (cleavage G.ulift.{v, u}) L X]
  exact inducedFunctor_comp_uliftDown.{v, u} G X.as.unop

/-- The transition factors the canonical cartesian lift through the chosen lift. -/
@[reassoc (attr := simp)]
theorem uliftToPseudofunctor_naturality_hom_app_fac (L : (forget G).Cleavage)
    {X Y : LocallyDiscrete Sᵒᵖ} (f : X ⟶ Y) (x : G.ulift.{v, u}.obj X) :
    fiberInclusion.map (((uliftToPseudofunctor G L).naturality f).hom.toNatTrans.app x) ≫
      L.hom f.as.unop (((uliftToPseudofunctor G L).app X).toFunctor.obj x) =
        cartesianLift ((ulift.equivalence.{v, u} G X).inverse.obj x) f.as.unop := by
  unfold uliftToPseudofunctor
  let M := cleavage G.ulift.{v, u}
  let D := uliftDown.{v, u} G
  erw [comp_naturality_hom_app]
  change fiberInclusion.map (((D.fiberFunctor _).map
      ((toFiberPullbackIso M f.as.unop).hom.app x)) ≫
      (D.fiberFunctorPullbackIso M L f.as.unop).inv.app ((toFiber _ _).obj x)) ≫ _ = _
  erw [fiberInclusion.map_comp, Category.assoc,
    D.fiberFunctorPullbackIso_inv_app_fac M L, BasedFunctor.mapCleavageHom_eq,
    Fiber.fiberInclusion_map_mapSquare_map, ← Functor.map_comp, toFiberPullbackIso_hom_app_fac]
  rfl

instance (L : (forget G).Cleavage) (X : LocallyDiscrete Sᵒᵖ) :
    ((uliftToPseudofunctor G L).app X).toFunctor.IsEquivalence := by
  rw [uliftToPseudofunctor_app]
  exact ((ulift.equivalence.{v, u} G X).symm.trans
    (Fiber.inducedFunctor (comp_const G X.as.unop)).asEquivalence).isEquivalence_functor

/-- Passing to the fibres of a Grothendieck construction preserves and
reflects descent after arbitrary reindexing, including for small fibres. -/
theorem isStack_comp_pseudofunctor_iff {D : Type*} [Category* D]
    (L : (forget G).Cleavage) (T : D ⥤ S)
    (J : GrothendieckTopology D) :
    (T.op.toPseudofunctor.comp L.pseudofunctor).IsStack J ↔
      (T.op.toPseudofunctor.comp G).IsStack J := by
  let η := T.op.toPseudofunctor.whiskerLeft (uliftToPseudofunctor G L)
  rw [← isStack_iff_of_isEquivalence η
    (fun U ↦ inferInstanceAs
      (((uliftToPseudofunctor G L).app ⟨op (T.obj U)⟩).toFunctor.IsEquivalence))]
  exact isStack_comp_ulift_iff G T

end CategoryTheory.Pseudofunctor.CoGrothendieck

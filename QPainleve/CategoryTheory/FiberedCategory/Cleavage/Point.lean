/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.FiberedCategory.Cleavage.Precomposition
public import TauCeti.CategoryTheory.Bicategory.Functor.Pi

/-! # The point determined by a family of cartesian arrows -/

public noncomputable section

namespace CategoryTheory.Functor.Cleavage

open Fiber Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

variable {C D S : Type*} [Category* C] [Category* D] [Category* S]
    {q : D ⥤ S} (K : q.Cleavage) (T : C ⥤ D)
    (hT : ∀ ⦃U V : C⦄ (f : U ⟶ V), q.IsCartesian (q.map (T.map f)) (T.map f))

local notation "R" =>
  Pseudofunctor.comp (Functor.toPseudofunctor (Functor.op (T ⋙ q))) K.pseudofunctor
local notation "A " X:arg => Fiber.mk (p := q) (a := T.obj (unop (LocallyDiscrete.as X))) rfl

/-- An arrow of a cartesian family identifies its source with the chosen pullback. -/
def pointIso {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) :
    A Y ≅ K.obj (q.map (T.map f.as.unop)) (A X) :=
  @isoOfIsCartesian _ _ _ _ q _ _ (A Y) (K.obj (q.map (T.map f.as.unop)) (A X)) _
    (q.map (T.map f.as.unop)) (T.map f.as.unop)
    (K.hom (q.map (T.map f.as.unop)) (A X)) (hT f.as.unop) (K.isCartesian _ _)

@[reassoc (attr := simp)] theorem pointIso_hom_fac {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) :
    fiberInclusion.map (K.pointIso T hT f).hom ≫ K.hom (q.map (T.map f.as.unop)) (A X) =
      T.map f.as.unop := by
  exact @isoOfIsCartesian_hom_fac _ _ _ _ q _ _ (A Y) (K.obj (q.map (T.map f.as.unop)) (A X)) _
    (q.map (T.map f.as.unop)) (T.map f.as.unop)
    (K.hom (q.map (T.map f.as.unop)) (A X)) (hT f.as.unop) (K.isCartesian _ _)

variable [q.IsFibered]

/-- A family with cartesian transition maps defines a point of the
pseudofunctor of the cleavage reindexed along its base. -/
@[expose] def point : TauCeti.Stack.terminal ⟶ R :=
  TauCeti.Stack.terminal.point (K := R) (fun X ↦ A X) (fun f ↦ K.pointIso T hT f)
    (fun X ↦ by
      apply Fiber.hom_ext
      erw [Functor.map_comp, K.fiberInclusion_map_comp_mapId_hom_app, pointIso_hom_fac]
      exact T.map_id _)
    (fun {X Y Z} f g ↦ by
      let F := T ⋙ q
      have := K.isCartesian_hom_comp_hom (F.map g.as.unop) (F.map f.as.unop)
        (F.map (f ≫ g).as.unop) (F.map_comp _ _).symm (A X)
      apply hom_ext_of_isCartesian (F.map (f ≫ g).as.unop)
        (K.hom (F.map g.as.unop) (K.obj (F.map f.as.unop) (A X)) ≫ K.hom (F.map f.as.unop) (A X))
      erw [Functor.map_comp, Category.assoc, K.comp_mapComp_hom_app_fac, pointIso_hom_fac,
        Functor.map_comp, Category.assoc, K.pullback_map_fac_assoc, pointIso_hom_fac,
        ← Category.assoc, pointIso_hom_fac]
      rfl)

@[simp] theorem point_app_toFunctor (X : LocallyDiscrete Cᵒᵖ) :
    ((K.point T hT).app X).toFunctor = (Functor.const _).obj (A X) := rfl

@[simp] theorem point_naturality_hom_app {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y)
    (x : TauCeti.Stack.terminal.obj X) :
    ((K.point T hT).naturality f).hom.toNatTrans.app x = (K.pointIso T hT f).hom := rfl

end CategoryTheory.Functor.Cleavage

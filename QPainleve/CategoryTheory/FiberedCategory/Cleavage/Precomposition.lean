/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.FiberedCategory.Pseudofunctor

/-! # Reindexing the pseudofunctor of a cleavage

The unit and composition comparisons, evaluated in the total category,
are characterized by the chosen cartesian arrows.
-/

public noncomputable section

namespace CategoryTheory.Functor.Cleavage

open Fiber Opposite Bicategory

variable {C D S : Type*} [Category* C] [Category* D] [Category* S]
    {q : D ⥤ S} [q.IsFibered] (K : q.Cleavage) (T : C ⥤ S)

local notation "R" => T.op.toPseudofunctor.comp K.pseudofunctor

/-- The flexible unit comparison viewed as a morphism in the total category. -/
@[simp] theorem fiberInclusion_map_pseudofunctor_mapId'_hom_app {X : LocallyDiscrete Sᵒᵖ}
    (f : X ⟶ X) (h : f = 𝟙 X) (a : Fiber q X.as.unop) :
    fiberInclusion.map ((K.pseudofunctor.mapId' f h).hom.toNatTrans.app a) =
      K.hom f.as.unop a := by
  subst f
  rw [Pseudofunctor.mapId'_eq_mapId]
  exact K.fiberInclusion_map_pullbackId_hom_app _ _

/-- The unit of the reindexed pseudofunctor is the chosen lift
of the image of the identity. -/
@[simp↓] theorem fiberInclusion_map_comp_mapId_hom_app (X : LocallyDiscrete Cᵒᵖ)
    (a : Fiber q (T.obj X.as.unop)) :
    fiberInclusion.map (((R).mapId X).hom.toNatTrans.app a) = K.hom (T.map (𝟙 _)) a := by
  rw [Pseudofunctor.comp_mapId_eq_mapId']
  exact K.fiberInclusion_map_pseudofunctor_mapId'_hom_app _ _ _

/-- The composition comparison after reindexing factors the lift
of the image of the composite through the successive lifts. -/
@[reassoc (attr := simp↓)] theorem comp_mapComp_hom_app_fac {X Y Z : LocallyDiscrete Cᵒᵖ}
    (f : X ⟶ Y) (g : Y ⟶ Z) (a : Fiber q (T.obj X.as.unop)) :
    fiberInclusion.map (((R).mapComp f g).hom.toNatTrans.app a) ≫
      K.hom (T.map g.as.unop) (K.obj (T.map f.as.unop) a) ≫ K.hom (T.map f.as.unop) a =
        K.hom (T.map (f ≫ g).as.unop) a := by
  rw [Pseudofunctor.comp_mapComp_eq_mapComp']
  erw [K.pseudofunctor_mapComp'_hom_toNatTrans_app]
  exact K.pullbackComp'_hom_app_fac _ _ _ _ _

end CategoryTheory.Functor.Cleavage

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Pseudofunctor
public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.SingleCoherence
public import QPainleve.AlgebraicGeometry.Modules.Pullback.Diagram

/-! # Single sheaves in a diagram of derived categories -/

public noncomputable section

open CategoryTheory Bicategory DerivedCategory TauCeti.AlgebraicGeometry.Descent

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable [∀ X : Scheme.{u}, HasDerivedCategory.{v} X.Modules]
    {J : Type*} [Category* J] (S : J ⥤ Scheme.{u}) {i j k : LocallyDiscrete Jᵒᵖ}

/-- The derived categories of a diagram of schemes with total derived pullbacks. -/
abbrev derivedOverDiagram : LocallyDiscrete Jᵒᵖ ⥤ᵖ Cat.{v, u + 1} :=
  S.op.toPseudofunctor.comp derivedModulesPseudofunctor

local notation "D" => derivedModulesPseudofunctor

private theorem id_aux {X : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : X ⟶ X) (e : f = 𝟙 X)
    (n : ℤ) (M : X.as.unop.Modules) :
    (f.as.unop.derivedPullbackSingleHom n).app M ≫
        (singleFunctor _ n).map ((modulesPseudofunctor.mapId' f e).hom.toNatTrans.app M) =
      ((D).mapId' f e).hom.toNatTrans.app ((singleFunctor _ n).obj M) := by
  subst f
  rw [Pseudofunctor.mapId'_eq_mapId, Pseudofunctor.mapId'_eq_mapId,
    derivedModulesPseudofunctor_mapId_hom_toNatTrans,
    modulesPseudofunctor_mapId_hom_toNatTrans]
  exact Hom.derivedPullbackSingleHom_id n M

/-- The comparison to a single sheaf respects the unit of a diagram. -/
@[reassoc] theorem derivedPullbackSingleHom_mapId (i : LocallyDiscrete Jᵒᵖ)
    (n : ℤ) (M : (S.obj i.as.unop).Modules) :
    ((S.map (𝟙 i.as.unop)).derivedPullbackSingleHom n).app M ≫
        (singleFunctor _ n).map (((overDiagram S).mapId i).hom.toNatTrans.app M) =
      ((derivedOverDiagram S).mapId i).hom.toNatTrans.app ((singleFunctor _ n).obj M) := by
  unfold overDiagram derivedOverDiagram
  rw [Pseudofunctor.comp_mapId_eq_mapId', Pseudofunctor.comp_mapId_eq_mapId']
  exact id_aux (S.op.toPseudofunctor.map (𝟙 i))
    (obj_ext_of_isDiscrete (S.op.toPseudofunctor.mapId i).hom) n M

private theorem comp_aux {X Y Z : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (e : f ≫ g = fg)
    (n : ℤ) (M : X.as.unop.Modules) :
    (fg.as.unop.derivedPullbackSingleHom n).app M ≫
        (singleFunctor _ n).map
          ((modulesPseudofunctor.mapComp' f g fg e).hom.toNatTrans.app M) =
      ((D).mapComp' f g fg e).hom.toNatTrans.app ((singleFunctor _ n).obj M) ≫
        g.as.unop.derivedPullback.map ((f.as.unop.derivedPullbackSingleHom n).app M) ≫
          (g.as.unop.derivedPullbackSingleHom n).app ((pullback f.as.unop).obj M) := by
  subst fg
  rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp,
    derivedModulesPseudofunctor_mapComp_hom_toNatTrans,
    modulesPseudofunctor_mapComp_hom_toNatTrans]
  erw [← cancel_epi ((g.as.unop.derivedPullbackComp f.as.unop).hom.app
    ((singleFunctor _ n).obj M)), Iso.hom_inv_id_app_assoc]
  erw [Hom.derivedPullbackComp_hom_app_comp_derivedPullbackSingleHom_assoc]
  erw [← Functor.map_comp, Iso.hom_inv_id_app,
    (singleFunctor Z.as.unop.Modules n).map_id, Category.comp_id]
  rfl

/-- Comparison with a sheaf in one degree is compatible with every pair
of composable arrows of a diagram, including non-flat transition maps. -/
@[reassoc] theorem derivedPullbackSingleHom_mapComp (a : i ⟶ j) (b : j ⟶ k)
    (n : ℤ) (M : (S.obj i.as.unop).Modules) :
    ((S.map (a ≫ b).as.unop).derivedPullbackSingleHom n).app M ≫
        (singleFunctor _ n).map (((overDiagram S).mapComp a b).hom.toNatTrans.app M) =
      ((derivedOverDiagram S).mapComp a b).hom.toNatTrans.app ((singleFunctor _ n).obj M) ≫
        (S.map b.as.unop).derivedPullback.map
          (((S.map a.as.unop).derivedPullbackSingleHom n).app M) ≫
        ((S.map b.as.unop).derivedPullbackSingleHom n).app
          ((pullback (S.map a.as.unop)).obj M) := by
  unfold overDiagram derivedOverDiagram
  rw [Pseudofunctor.comp_mapComp_eq_mapComp', Pseudofunctor.comp_mapComp_eq_mapComp']
  exact comp_aux (S.op.toPseudofunctor.map a) (S.op.toPseudofunctor.map b)
    (S.op.toPseudofunctor.map (a ≫ b))
    (obj_ext_of_isDiscrete (S.op.toPseudofunctor.mapComp a b).hom).symm n M

end AlgebraicGeometry.Scheme.Modules

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Basic
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Monoidal

/-!
# Pullback of modules along a diagram of schemes
-/

public noncomputable section

open CategoryTheory Bicategory Opposite TauCeti.AlgebraicGeometry.Descent

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {C : Type*} [Category* C] (S : C ⥤ Scheme.{u}) {X Y Z : C}

/-- Modules on the members of a diagram of schemes with their pullbacks. -/
abbrev overDiagram : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  S.op.toPseudofunctor.comp modulesPseudofunctor

-- Keep the original tensor and pullback data on the diagram. Rebuilding the structures
-- field by field makes conversions between a fibre and its sheaf category expensive.
instance (X : LocallyDiscrete Cᵒᵖ) : MonoidalCategory ((overDiagram S).obj X) :=
  (inferInstance : MonoidalCategory (S.obj X.as.unop).Modules)

instance {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) :
    ((overDiagram S).map f).toFunctor.Monoidal :=
  (inferInstance : (pullback (S.map f.as.unop)).Monoidal)

instance : (overDiagram S).IsMonoidal :=
  Pseudofunctor.compIsMonoidal S.op.toPseudofunctor modulesPseudofunctor

instance (X : LocallyDiscrete Cᵒᵖ) : Balanced ((overDiagram S).obj X) :=
  inferInstanceAs (Balanced (S.obj X.as.unop).Modules)

instance (X : LocallyDiscrete Cᵒᵖ) : Limits.HasImages ((overDiagram S).obj X) :=
  inferInstanceAs (Limits.HasImages (S.obj X.as.unop).Modules)

instance (X : LocallyDiscrete Cᵒᵖ) : Limits.HasEqualizers ((overDiagram S).obj X) :=
  inferInstanceAs (Limits.HasEqualizers (S.obj X.as.unop).Modules)

instance (X : LocallyDiscrete Cᵒᵖ) : WellPowered.{u} ((overDiagram S).obj X) :=
  inferInstanceAs (WellPowered.{u} (S.obj X.as.unop).Modules)

instance (X : LocallyDiscrete Cᵒᵖ) : Limits.HasWidePullbacks.{u} ((overDiagram S).obj X) :=
  inferInstanceAs (Limits.HasWidePullbacks.{u} (S.obj X.as.unop).Modules)

instance {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) :
    ((overDiagram S).map f).toFunctor.PreservesEpimorphisms :=
  inferInstanceAs (pullback (S.map f.as.unop)).PreservesEpimorphisms

/-- Unit comparison at any representative of the identity map. -/
theorem _root_.TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor_mapId'_hom_app
    {T : Scheme.{u}} (f : T ⟶ T) (h : f = 𝟙 T)
    (M : T.Modules) :
    (modulesPseudofunctor.mapId' f.op.toLoc (by rw [h]; rfl)).hom.toNatTrans.app M =
      (pullbackCongr h).hom.app M ≫ (pullbackId _).hom.app M := by
  subst f
  erw [Pseudofunctor.mapId'_eq_mapId, modulesPseudofunctor_mapId_hom_toNatTrans]
  exact (Category.id_comp _).symm

/-- Inverse unit comparison at any representative of the identity map. -/
theorem _root_.TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor_mapId'_inv_app
    {T : Scheme.{u}} (f : T ⟶ T) (h : f = 𝟙 T)
    (M : T.Modules) :
    (modulesPseudofunctor.mapId' f.op.toLoc (by rw [h]; rfl)).inv.toNatTrans.app M =
      (pullbackId _).inv.app M ≫ (pullbackCongr h).inv.app M := by
  subst f
  erw [Pseudofunctor.mapId'_eq_mapId, modulesPseudofunctor_mapId_inv_toNatTrans]
  exact (Category.comp_id _).symm

/-- Unit comparison of the diagram, accounting for the functor identity law. -/
@[reassoc] theorem overDiagram_mapId_hom_app (M : (S.obj X).Modules) :
    ((overDiagram S).mapId (.mk (op X))).hom.toNatTrans.app M =
      (pullbackCongr (S.map_id X)).hom.app M ≫ (pullbackId _).hom.app M := by
  unfold overDiagram
  erw [Pseudofunctor.comp_mapId_eq_mapId']
  exact modulesPseudofunctor_mapId'_hom_app _ (S.map_id X) M

/-- Inverse unit comparison of the diagram, accounting for the functor identity law. -/
@[reassoc] theorem overDiagram_mapId_inv_app (M : (S.obj X).Modules) :
    ((overDiagram S).mapId (.mk (op X))).inv.toNatTrans.app M =
      (pullbackId _).inv.app M ≫ (pullbackCongr (S.map_id X)).inv.app M := by
  unfold overDiagram
  erw [Pseudofunctor.comp_mapId_eq_mapId']
  exact modulesPseudofunctor_mapId'_inv_app _ (S.map_id X) M

/-- Composition comparison of the diagram, accounting for the functor composition law. -/
@[reassoc] theorem overDiagram_mapComp_hom_app (f : X ⟶ Y) (g : Y ⟶ Z) (M : (S.obj Z).Modules) :
    ((overDiagram S).mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app M =
      (pullbackCongr (S.map_comp f g).symm).inv.app M ≫
        (pullbackComp (S.map f) (S.map g)).inv.app M := by
  unfold overDiagram
  erw [Pseudofunctor.comp_mapComp_eq_mapComp']
  exact modulesPseudofunctor_mapComp'_hom_toNatTrans_app _ _ _ (S.map_comp f g).symm M

/-- Inverse composition comparison of the diagram, accounting for the functor composition law. -/
@[reassoc] theorem overDiagram_mapComp_inv_app (f : X ⟶ Y) (g : Y ⟶ Z) (M : (S.obj Z).Modules) :
    ((overDiagram S).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app M =
      (pullbackComp (S.map f) (S.map g)).hom.app M ≫
        (pullbackCongr (S.map_comp f g).symm).hom.app M := by
  unfold overDiagram
  erw [Pseudofunctor.comp_mapComp_eq_mapComp']
  exact modulesPseudofunctor_mapComp'_inv_toNatTrans_app _ _ _ (S.map_comp f g).symm M

section

open MonoidalCategory CategoryTheory.Functor.LaxMonoidal
open scoped CategoryTheory.Obj

variable {S} (A : Pseudofunctor.MonoidFamily (overDiagram S))

local notation "O" X:arg => LocallyDiscrete.mk (op X)

/-- The algebra of scalars over a scheme of the diagram. -/
abbrev algebraAt (X : C) : Mon (S.obj X).Modules := A.obj (O X)

/-- The comparison of scalars for a morphism in the diagram. -/
abbrev algebraAtMap (f : X ⟶ Y) : algebraAt A X ⟶ (pullback (S.map f)).mapMon.obj (algebraAt A Y) :=
  A.map f.op.toLoc

/-- The comparison of algebras along a diagram arrow preserves the monoid structure. -/
instance algebraAtMap_isMonHom (f : X ⟶ Y) :
    IsMonHom (N := (pullback (S.map f)).obj (algebraAt A Y).X) (algebraAtMap A f).hom :=
  (algebraAtMap A f).isMonHom_hom

end

end AlgebraicGeometry.Scheme.Modules

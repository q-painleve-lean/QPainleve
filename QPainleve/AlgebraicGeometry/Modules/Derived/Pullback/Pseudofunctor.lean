/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Coherence
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-! # The pseudofunctor of unbounded derived categories of scheme modules -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor Bicategory Opposite DerivedCategory

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable [∀ X : Scheme.{u}, HasDerivedCategory.{v} X.Modules]

/-- Unbounded derived categories on schemes, contravariantly functorial by total
left derived pullback. The transition functors need no flatness hypothesis. -/
@[expose] def derivedModulesPseudofunctor :
    LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{v, u + 1} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun X : Scheme.{u}ᵒᵖ ↦ Cat.of (DerivedCategory X.unop.Modules))
    (fun f ↦ f.unop.derivedPullback)
    (fun X ↦ Hom.derivedPullbackIdIso X.unop)
    (fun f g fg e ↦ ((g.unop.derivedPullbackCompIso f.unop).symm ≪≫
      (congrArg Quiver.Hom.unop e).derivedPullbackCongr).symm)
    (by
      intro A B C D f g h fg gh fgh hfg hgh hfgh K
      subst fg gh fgh
      have e := NatTrans.congr_app
        (congrArg Iso.inv (h.unop.derivedPullback_assoc g.unop f.unop)) K
      simpa only [Iso.symm_hom, Iso.trans_inv, NatTrans.comp_app, isoWhiskerLeft_inv,
        isoWhiskerRight_inv, whiskerLeft_app, whiskerRight_app, Iso.symm_inv,
        associator_hom_app, Category.comp_id, Hom.derivedPullbackCongr_refl, Iso.refl_inv,
        NatTrans.id_app, Category.id_comp, Category.assoc] using! e.symm)
    (by
      intro A B f K
      have e := NatTrans.congr_app (congrArg Iso.hom f.unop.derivedPullback_comp_id) K
      simp at e
      simp [← e])
    (by
      intro A B f K
      have e := NatTrans.congr_app (congrArg Iso.hom f.unop.derivedPullback_id_comp) K
      simp at e
      simp [← e])

local notation "D" => derivedModulesPseudofunctor

variable {X Y Z : LocallyDiscrete Scheme.{u}ᵒᵖ}

@[simp] theorem derivedModulesPseudofunctor_obj (X : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (D).obj X = Cat.of (DerivedCategory X.as.unop.Modules) := by rfl

@[simp] theorem derivedModulesPseudofunctor_map_toFunctor (f : X ⟶ Y) :
    ((D).map f).toFunctor = f.as.unop.derivedPullback := by rfl

@[simp] theorem derivedModulesPseudofunctor_mapId_hom_toNatTrans
    (X : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((D).mapId X).hom.toNatTrans = (Hom.derivedPullbackIdIso X.as.unop).hom := by rfl

@[simp] theorem derivedModulesPseudofunctor_mapId_inv_toNatTrans
    (X : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((D).mapId X).inv.toNatTrans = (Hom.derivedPullbackIdIso X.as.unop).inv := by rfl

@[simp] theorem derivedModulesPseudofunctor_mapComp_hom_toNatTrans (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((D).mapComp f g).hom.toNatTrans = (g.as.unop.derivedPullbackCompIso f.as.unop).hom := by
  change ((g.as.unop.derivedPullbackCompIso f.as.unop).symm ≪≫
    (Eq.refl _).derivedPullbackCongr).inv = _
  simp

@[simp] theorem derivedModulesPseudofunctor_mapComp_inv_toNatTrans (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((D).mapComp f g).inv.toNatTrans = (g.as.unop.derivedPullbackCompIso f.as.unop).inv := by
  change ((g.as.unop.derivedPullbackCompIso f.as.unop).symm ≪≫
    (Eq.refl _).derivedPullbackCongr).hom = _
  simp

/-- Unit comparison at any representative of the identity map. -/
theorem derivedModulesPseudofunctor_mapId'_hom_app {T : Scheme.{u}} (f : T ⟶ T)
    (h : f = 𝟙 T) (K : DerivedCategory T.Modules) :
    ((D).mapId' f.op.toLoc (by rw [h]; rfl)).hom.toNatTrans.app K =
      h.derivedPullbackCongr.hom.app K ≫ (Hom.derivedPullbackIdIso T).hom.app K := by
  subst f
  erw [Pseudofunctor.mapId'_eq_mapId, derivedModulesPseudofunctor_mapId_hom_toNatTrans]
  simp only [Hom.derivedPullbackCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]

/-- Inverse unit comparison at any representative of the identity map. -/
theorem derivedModulesPseudofunctor_mapId'_inv_app {T : Scheme.{u}} (f : T ⟶ T)
    (h : f = 𝟙 T) (K : DerivedCategory T.Modules) :
    ((D).mapId' f.op.toLoc (by rw [h]; rfl)).inv.toNatTrans.app K =
      (Hom.derivedPullbackIdIso T).inv.app K ≫ h.derivedPullbackCongr.inv.app K := by
  subst f
  erw [Pseudofunctor.mapId'_eq_mapId, derivedModulesPseudofunctor_mapId_inv_toNatTrans]
  simp only [Hom.derivedPullbackCongr_refl, Iso.refl_inv, NatTrans.id_app, Category.comp_id]

/-- Composition comparison at a chosen factorization of a scheme morphism. -/
theorem derivedModulesPseudofunctor_mapComp'_hom_app {A B C : Scheme.{u}} (a : B ⟶ C)
    (b : A ⟶ B) (c : A ⟶ C) (h : b ≫ a = c) (K : DerivedCategory C.Modules) :
    ((D).mapComp' a.op.toLoc b.op.toLoc c.op.toLoc (by rw [← h]; rfl)).hom.toNatTrans.app K =
      h.derivedPullbackCongr.inv.app K ≫ (b.derivedPullbackCompIso a).hom.app K := by
  subst c
  erw [Pseudofunctor.mapComp'_eq_mapComp, derivedModulesPseudofunctor_mapComp_hom_toNatTrans]
  simp only [Hom.derivedPullbackCongr_refl, Iso.refl_inv, NatTrans.id_app, Category.id_comp]
  rfl

/-- Inverse composition comparison at a chosen factorization of a scheme morphism. -/
theorem derivedModulesPseudofunctor_mapComp'_inv_app {A B C : Scheme.{u}} (a : B ⟶ C)
    (b : A ⟶ B) (c : A ⟶ C) (h : b ≫ a = c) (K : DerivedCategory C.Modules) :
    ((D).mapComp' a.op.toLoc b.op.toLoc c.op.toLoc (by rw [← h]; rfl)).inv.toNatTrans.app K =
      (b.derivedPullbackCompIso a).inv.app K ≫ h.derivedPullbackCongr.hom.app K := by
  subst c
  erw [Pseudofunctor.mapComp'_eq_mapComp, derivedModulesPseudofunctor_mapComp_inv_toNatTrans]
  simp only [Hom.derivedPullbackCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id]
  rfl

variable {J : Type*} [Category* J] (S : J ⥤ Scheme.{u}) {i j k : J}

/-- The derived categories of a diagram of schemes with total derived pullbacks. -/
abbrev derivedOverDiagram : LocallyDiscrete Jᵒᵖ ⥤ᵖ Cat.{v, u + 1} :=
  S.op.toPseudofunctor.comp derivedModulesPseudofunctor

/-- The unit comparison transports derived pullback along the identity law of the diagram. -/
@[reassoc] theorem derivedOverDiagram_mapId_hom_app (K : DerivedCategory (S.obj i).Modules) :
    ((derivedOverDiagram S).mapId (.mk (op i))).hom.toNatTrans.app K =
      (S.map_id i).derivedPullbackCongr.hom.app K ≫
        (Hom.derivedPullbackIdIso (S.obj i)).hom.app K := by
  unfold derivedOverDiagram
  erw [Pseudofunctor.comp_mapId_eq_mapId']
  exact derivedModulesPseudofunctor_mapId'_hom_app _ (S.map_id i) K

/-- Inverse unit comparison for derived pullbacks along the diagram. -/
@[reassoc] theorem derivedOverDiagram_mapId_inv_app (K : DerivedCategory (S.obj i).Modules) :
    ((derivedOverDiagram S).mapId (.mk (op i))).inv.toNatTrans.app K =
      (Hom.derivedPullbackIdIso (S.obj i)).inv.app K ≫
        (S.map_id i).derivedPullbackCongr.inv.app K := by
  unfold derivedOverDiagram
  erw [Pseudofunctor.comp_mapId_eq_mapId']
  exact derivedModulesPseudofunctor_mapId'_inv_app _ (S.map_id i) K

/-- Composition comparison for derived pullbacks along two arrows of the diagram. -/
@[reassoc] theorem derivedOverDiagram_mapComp_hom_app (f : i ⟶ j) (g : j ⟶ k)
    (K : DerivedCategory (S.obj k).Modules) :
    ((derivedOverDiagram S).mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app K =
      (S.map_comp f g).symm.derivedPullbackCongr.inv.app K ≫
        ((S.map f).derivedPullbackCompIso (S.map g)).hom.app K := by
  unfold derivedOverDiagram
  erw [Pseudofunctor.comp_mapComp_eq_mapComp']
  exact derivedModulesPseudofunctor_mapComp'_hom_app _ _ _ (S.map_comp f g).symm K

/-- Inverse composition comparison for derived pullbacks along two arrows of the diagram. -/
@[reassoc] theorem derivedOverDiagram_mapComp_inv_app (f : i ⟶ j) (g : j ⟶ k)
    (K : DerivedCategory (S.obj k).Modules) :
    ((derivedOverDiagram S).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app K =
      ((S.map f).derivedPullbackCompIso (S.map g)).inv.app K ≫
        (S.map_comp f g).symm.derivedPullbackCongr.hom.app K := by
  unfold derivedOverDiagram
  erw [Pseudofunctor.comp_mapComp_eq_mapComp']
  exact derivedModulesPseudofunctor_mapComp'_inv_app _ _ _ (S.map_comp f g).symm K

end AlgebraicGeometry.Scheme.Modules

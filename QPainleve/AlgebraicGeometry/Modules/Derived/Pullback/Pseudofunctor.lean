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
    (fun X ↦ X.unop.derivedPullbackId)
    (fun f g fg e ↦ (g.unop.derivedPullbackComp f.unop ≪≫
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
    ((D).mapId X).hom.toNatTrans = X.as.unop.derivedPullbackId.hom := by rfl

@[simp] theorem derivedModulesPseudofunctor_mapId_inv_toNatTrans
    (X : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((D).mapId X).inv.toNatTrans = X.as.unop.derivedPullbackId.inv := by rfl

@[simp] theorem derivedModulesPseudofunctor_mapComp_hom_toNatTrans (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((D).mapComp f g).hom.toNatTrans = (g.as.unop.derivedPullbackComp f.as.unop).inv := by
  change (g.as.unop.derivedPullbackComp f.as.unop ≪≫
    (Eq.refl _).derivedPullbackCongr).inv = _
  simp

@[simp] theorem derivedModulesPseudofunctor_mapComp_inv_toNatTrans (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((D).mapComp f g).inv.toNatTrans = (g.as.unop.derivedPullbackComp f.as.unop).hom := by
  change (g.as.unop.derivedPullbackComp f.as.unop ≪≫
    (Eq.refl _).derivedPullbackCongr).hom = _
  simp

end AlgebraicGeometry.Scheme.Modules

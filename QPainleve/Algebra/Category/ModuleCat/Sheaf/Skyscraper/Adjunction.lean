/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Sheaf.LinearStalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Skyscraper

/-! # The adjunction between linear stalks and skyscraper sheaves -/

public noncomputable section

open CategoryTheory TopologicalSpace Opposite TauCeti.SheafOfModules

universe u

namespace SheafOfModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
  (x : X)

local notation "Rx" => TopCat.Presheaf.stalk (C := CommRingCat) R.obj x

/-- The skyscraper functor at a point of a ringed space. The object part is exposed so
that sections over an open `U` can be evaluated directly on `PLift (x ∈ U)`. -/
@[expose] def skyscraperFunctor : ModuleCat.{u} Rx ⥤ SheafOfModules.{u} (ringCatSheaf R) :=
  Adjunction.rightAdjointOfEquiv (F := stalkFunctor R x) (G_obj := fun T ↦ skyscraper R x T)
    (fun M T ↦ ModuleCat.homEquiv.trans (skyscraperHomEquiv x T M))
    (fun _ M T f g ↦ skyscraperHomEquiv_naturality_left x T M f g.hom)

@[simp] theorem skyscraperFunctor_obj (T : ModuleCat.{u} Rx) :
    (skyscraperFunctor R x).obj T = skyscraper R x T := rfl

/-- Skyscraper sheaves are right adjoint to the linear stalk functor. -/
def stalkSkyscraperAdjunction : stalkFunctor R x ⊣ skyscraperFunctor R x :=
  Adjunction.adjunctionOfEquivRight (F := stalkFunctor R x) (G_obj := fun T ↦ skyscraper R x T)
    (fun M T ↦ ModuleCat.homEquiv.trans (skyscraperHomEquiv x T M))
    (fun _ M T f g ↦ skyscraperHomEquiv_naturality_left x T M f g.hom)

/-- The adjunction uses the stalk–skyscraper correspondence on linear maps. -/
theorem stalkSkyscraperAdjunction_homEquiv
    (M : SheafOfModules.{u} (ringCatSheaf R)) (T : ModuleCat.{u} Rx) :
    (stalkSkyscraperAdjunction R x).homEquiv M T =
      ModuleCat.homEquiv.trans (skyscraperHomEquiv x T M) := by
  unfold stalkSkyscraperAdjunction Adjunction.adjunctionOfEquivRight
  erw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

@[simp] theorem stalkSkyscraperAdjunction_homEquiv_apply
    (M : SheafOfModules.{u} (ringCatSheaf R)) (T : ModuleCat.{u} Rx)
    (f : (stalkFunctor R x).obj M ⟶ T) :
    dsimp% only [skyscraperFunctor_obj]
    (stalkSkyscraperAdjunction R x).homEquiv M T f = skyscraperHomEquiv x T M f.hom := by
  rw [stalkSkyscraperAdjunction_homEquiv]
  rfl

@[simp] theorem stalkSkyscraperAdjunction_homEquiv_symm_apply
    (M : SheafOfModules.{u} (ringCatSheaf R)) (T : ModuleCat.{u} Rx)
    (f : M ⟶ (skyscraperFunctor R x).obj T) :
    dsimp% only [skyscraperFunctor_obj]
    ((stalkSkyscraperAdjunction R x).homEquiv M T).symm f =
      ModuleCat.ofHom ((skyscraperHomEquiv x T M).symm f) := by
  rw [stalkSkyscraperAdjunction_homEquiv]
  rfl

/-- The skyscraper functor applies a linear map pointwise to sections. -/
@[simp] theorem skyscraperFunctor_map_val_app_apply {T T' : ModuleCat.{u} Rx}
    (f : T ⟶ T') (U : (Opens X)ᵒᵖ) (s : ((skyscraperFunctor R x).obj T).val.obj U)
    (p : PLift (x ∈ U.unop)) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj,
      skyscraperFunctor_obj, skyscraper_val]
    ((skyscraperFunctor R x).map f).val.app U s p = f (s p) := by
  refine (skyscraperHomEquiv_apply_val_app_apply x T' (skyscraper R x T)
    (f.hom ∘ₗ (skyscraperHomEquiv x T (skyscraper R x T)).symm (𝟙 _)) U s p).trans ?_
  exact congrArg f (skyscraperHomEquiv_symm_apply_germ x T _ (𝟙 _) _ p.down s)

/-- The counit is evaluation at the support point of the skyscraper. -/
@[simp] theorem stalkSkyscraperAdjunction_counit_app (T : ModuleCat.{u} Rx) :
    (stalkSkyscraperAdjunction R x).counit.app T =
      (skyscraperStalkEquiv R x T).toModuleIso.hom := by
  rw [← Adjunction.homEquiv_symm_id, stalkSkyscraperAdjunction_homEquiv]
  ext t
  obtain ⟨U, hx, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (skyscraper R x T).val.presheaf t
  exact (skyscraperHomEquiv_symm_apply_germ x T _ (𝟙 _) U hx s).trans
    (skyscraperStalkEquiv_germ x T U hx s).symm

instance : IsIso (stalkSkyscraperAdjunction R x).counit := by
  have (T : ModuleCat.{u} Rx) : IsIso ((stalkSkyscraperAdjunction R x).counit.app T) := by
    rw [stalkSkyscraperAdjunction_counit_app]
    exact inferInstanceAs (IsIso (skyscraperStalkEquiv R x T).toModuleIso.hom)
  exact NatIso.isIso_of_isIso_app _

instance : (skyscraperFunctor R x).Full :=
  (stalkSkyscraperAdjunction R x).fullyFaithfulROfIsIsoCounit.full

instance : (skyscraperFunctor R x).Faithful :=
  (stalkSkyscraperAdjunction R x).fullyFaithfulROfIsIsoCounit.faithful

end SheafOfModules

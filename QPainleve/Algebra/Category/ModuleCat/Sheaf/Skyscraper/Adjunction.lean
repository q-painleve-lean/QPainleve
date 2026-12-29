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

/-- The skyscraper functor at a point of a ringed space. -/
def skyscraperFunctor : ModuleCat.{u} Rx ⥤ SheafOfModules.{u} (ringCatSheaf R) :=
  Adjunction.rightAdjointOfEquiv (F := stalkFunctor R x) (G_obj := fun T ↦ skyscraper R x T)
    (fun M T ↦ ModuleCat.homEquiv.trans (skyscraperHomEquiv x T M))
    (fun _ M T f g ↦ skyscraperHomEquiv_naturality_left x T M f g.hom)

@[simp] theorem skyscraperFunctor_obj (T : ModuleCat.{u} Rx) :
    (skyscraperFunctor R x).obj T = skyscraper R x T := (rfl)

/-- Skyscraper sheaves are right adjoint to the linear stalk functor. -/
def stalkSkyscraperAdjunction : stalkFunctor R x ⊣ skyscraperFunctor R x :=
  Adjunction.adjunctionOfEquivRight (F := stalkFunctor R x) (G_obj := fun T ↦ skyscraper R x T)
    (fun M T ↦ ModuleCat.homEquiv.trans (skyscraperHomEquiv x T M))
    (fun _ M T f g ↦ skyscraperHomEquiv_naturality_left x T M f g.hom)

instance : (stalkFunctor R x).IsLeftAdjoint :=
  (stalkSkyscraperAdjunction R x).isLeftAdjoint

instance : (skyscraperFunctor R x).IsRightAdjoint :=
  (stalkSkyscraperAdjunction R x).isRightAdjoint

/-- The adjunction uses the stalk–skyscraper correspondence on linear maps. -/
theorem stalkSkyscraperAdjunction_homEquiv
    (M : SheafOfModules.{u} (ringCatSheaf R)) (T : ModuleCat.{u} Rx) :
    (stalkSkyscraperAdjunction R x).homEquiv M T =
      (ModuleCat.homEquiv.trans (skyscraperHomEquiv x T M)).trans
        (eqToIso (skyscraperFunctor_obj R x T)).symm.homToEquiv := by
  unfold stalkSkyscraperAdjunction Adjunction.adjunctionOfEquivRight
  erw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

@[simp] theorem stalkSkyscraperAdjunction_homEquiv_apply
    (M : SheafOfModules.{u} (ringCatSheaf R)) (T : ModuleCat.{u} Rx)
    (f : (stalkFunctor R x).obj M ⟶ T) :
    (stalkSkyscraperAdjunction R x).homEquiv M T f =
      skyscraperHomEquiv x T M f.hom ≫ eqToHom (skyscraperFunctor_obj R x T).symm := by
  rw [stalkSkyscraperAdjunction_homEquiv]
  rfl

@[simp] theorem stalkSkyscraperAdjunction_homEquiv_symm_apply
    (M : SheafOfModules.{u} (ringCatSheaf R)) (T : ModuleCat.{u} Rx)
    (f : M ⟶ (skyscraperFunctor R x).obj T) :
    ((stalkSkyscraperAdjunction R x).homEquiv M T).symm f =
      ModuleCat.ofHom ((skyscraperHomEquiv x T M).symm
        (f ≫ eqToHom (skyscraperFunctor_obj R x T))) := by
  rw [stalkSkyscraperAdjunction_homEquiv]
  rfl

/-- The skyscraper functor applies a linear map pointwise to sections. -/
@[simp↓] theorem skyscraperFunctor_map_val_app_apply {T T' : ModuleCat.{u} Rx}
    (f : T ⟶ T') (U : (Opens X)ᵒᵖ) (s : (skyscraper R x T).val.obj U)
    (p : PLift (x ∈ U.unop)) :
    (eqToHom (skyscraperFunctor_obj R x T).symm ≫ (skyscraperFunctor R x).map f ≫
      eqToHom (skyscraperFunctor_obj R x T')).val.app U s p = f (s p) := by
  refine (skyscraperHomEquiv_apply_val_app_apply x T' (skyscraper R x T)
    (f.hom ∘ₗ (skyscraperHomEquiv x T (skyscraper R x T)).symm (𝟙 _)) U s p).trans ?_
  exact congrArg f (skyscraperHomEquiv_symm_apply_germ x T _ (𝟙 _) _ p.down s)

/-- The counit is evaluation at the support point of the skyscraper. -/
@[simp] theorem stalkSkyscraperAdjunction_counit_app (T : ModuleCat.{u} Rx) :
    (stalkSkyscraperAdjunction R x).counit.app T =
      (stalkFunctor R x).map (eqToHom (skyscraperFunctor_obj R x T)) ≫
        (skyscraperStalkEquiv R x T).toModuleIso.hom := by
  rw [← Adjunction.homEquiv_symm_id, stalkSkyscraperAdjunction_homEquiv_symm_apply,
    Category.id_comp]
  change ModuleCat.ofHom ((skyscraperHomEquiv x T (skyscraper R x T)).symm (𝟙 _)) =
    (stalkFunctor R x).map (𝟙 (skyscraper R x T)) ≫ _
  erw [(stalkFunctor R x).map_id, Category.id_comp]
  -- The stalk equivalence is opaque. Test on its inverse using the section over ⊤.
  ext t
  obtain ⟨y, rfl⟩ := (skyscraperStalkEquiv R x T).symm.surjective t
  change (skyscraperHomEquiv x T _).symm (𝟙 _) _ = skyscraperStalkEquiv R x T _
  rw [LinearEquiv.apply_symm_apply, skyscraperStalkEquiv_symm_apply x T ⊤ trivial]
  exact skyscraperHomEquiv_symm_apply_germ x T _ (𝟙 _) ⊤ trivial _

instance : IsIso (stalkSkyscraperAdjunction R x).counit := by
  have (T : ModuleCat.{u} Rx) : IsIso ((stalkSkyscraperAdjunction R x).counit.app T) := by
    rw [stalkSkyscraperAdjunction_counit_app]
    exact inferInstanceAs (IsIso (((stalkFunctor R x).mapIso
      (eqToIso (skyscraperFunctor_obj R x T))) ≪≫ (skyscraperStalkEquiv R x T).toModuleIso).hom)
  exact NatIso.isIso_of_isIso_app _

instance : (skyscraperFunctor R x).Full :=
  (stalkSkyscraperAdjunction R x).fullyFaithfulROfIsIsoCounit.full

instance : (skyscraperFunctor R x).Faithful :=
  (stalkSkyscraperAdjunction R x).fullyFaithfulROfIsIsoCounit.faithful

end SheafOfModules

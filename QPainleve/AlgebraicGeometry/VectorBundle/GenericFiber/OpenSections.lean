/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.GenericFiber.Open
public import QPainleve.AlgebraicGeometry.Modules.Pullback.AffineOpen.Hom

/-! # Computing the generic fibre of a map on an open by sections -/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {U : X.Opens} [Nonempty U]
    {E F : FiniteLocallyFreeSheaf X}
    (a : (pullback U.ι).obj E ⟶ (pullback U.ι).obj F)

local notation "η" => Scheme.fromSpecStalk X (genericPoint X)
local notation "j" => Scheme.Opens.fromSpecStalkOfMem U (genericPoint X) (Scheme.genericPoint_mem U)
local notation "w" =>
  Scheme.Opens.fromSpecStalkOfMem_ι U (genericPoint X) (Scheme.genericPoint_mem U)
local notation "δ" => Scheme.Modules.pullbackCompIsoOfEq w
local notation "γ" => genericFiberOnOpenIso U
local notation "Γ₀" => moduleSpecΓFunctor

private theorem genericFiberOnOpen_map_hom :
    ((γ).inv.app E ≫ (genericFiberOnOpen U).map a ≫ (γ).hom.app F).hom =
      eqToHom (genericFiber_obj_obj E) ≫
        (Γ₀).map ((δ).inv.app E.obj ≫ (Scheme.Modules.pullback j).map (toModuleHom a) ≫
          (δ).hom.app F.obj) ≫ eqToHom (genericFiber_obj_obj F).symm := by
  rw [genericFiberOnOpenIso_inv_app, genericFiberOnOpenIso_hom_app]
  have h (G H : (finiteProjectiveModules X.functionField).FullSubcategory) (e : G = H) :
      (eqToHom e).hom = eqToHom (congrArg (fun M ↦ M.obj) e) :=
    eqToHom_map (finiteProjectiveModules X.functionField).ι e
  have ha := (eqToIso (genericFiberOnOpen_def U)).hom.naturality a
  simp only [eqToIso.hom, eqToHom_app, Functor.comp_map] at ha
  rw [← Category.assoc ((genericFiberOnOpen U).map a), ha]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc _ _ (eqToHom _), ← Category.assoc _ _ (eqToHom _),
    ← Category.assoc _ _ (eqToHom _)]
  rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc]
  have hw :
      (((pullbackCompIsoOfEq w).inv.app E) ≫ (pullback j).map a ≫
        (pullbackCompIsoOfEq w).hom.app F).hom =
      eqToHom (pullback_obj_obj η E) ≫
        ((δ).inv.app E.obj ≫ (Scheme.Modules.pullback j).map (toModuleHom a) ≫
          (δ).hom.app F.obj) ≫ eqToHom (pullback_obj_obj η F).symm := by
    simp only [ObjectProperty.FullSubcategory.comp_hom, pullbackCompIsoOfEq_inv_app_hom,
      pullbackCompIsoOfEq_hom_app_hom, pullback_map_hom, toModuleHom_def,
      Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc]
  simp only [ObjectProperty.FullSubcategory.comp_hom, h, finiteProjectiveEquiv_inverse_map_hom]
  simp only [ObjectProperty.FullSubcategory.comp_hom] at hw
  rw [hw]
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  erw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_trans_assoc,
    eqToHom_trans]
  · rw [genericFiber_def]; rfl
  · rfl

open _root_.AlgebraicGeometry.Scheme.Modules

/-- On an affine open the induced map of generic fibres sends a section
to the generic value of its image under the corresponding linear map. -/
theorem genericFiberOnOpen_map_sectionsToGenericFiber (hU : IsAffineOpen U)
    (s : Γ(E.obj, U)) :
    ((γ).inv.app E ≫ (genericFiberOnOpen U).map a ≫ (γ).hom.app F).hom
        (E.sectionsToGenericFiber U s) =
      F.sectionsToGenericFiber U (affineOpenHomEquiv hU E.obj F.obj (toModuleHom a) s) := by
  let M := (Scheme.Modules.pullback η).obj F.obj
  apply M.moduleSpecΓAddEquiv.injective.comp
    (ConcreteCategory.bijective_of_isIso (eqToHom (genericFiber_obj_obj F))).1
  dsimp only [Function.comp_apply]
  rw [genericFiberOnOpen_map_hom, ← ModuleCat.comp_apply, Category.assoc, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id, ModuleCat.comp_apply,
    Scheme.Modules.Hom.moduleSpecΓAddEquiv_naturality,
    sectionsToGenericFiber_apply, sectionsToGenericFiber_apply]
  have h (N : X.Modules) (t : Γ(N, U)) :=
    Scheme.Modules.pullbackCompIsoOfEq_hom_app_pullbackSectionsLE w N U ⊤
      U.ι_preimage_self.ge ⊤ (Scheme.Hom.preimage_top j).ge t
  rw [← h E.obj s, ← h F.obj, pullbackSectionsLE_affineOpenHomEquiv, Hom.comp_app_apply,
    Hom.comp_app_apply, ← Hom.comp_app_apply ((δ).hom.app E.obj), Iso.hom_inv_id_app,
    ← Hom.comp_app_apply _ ((Scheme.Modules.pullback j).map (toModuleHom a)), Category.id_comp,
    Scheme.Hom.pullbackSectionsLE_naturality]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

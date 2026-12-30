/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Stalk
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk
import QPainleve.Algebra.Category.ModuleCat.Sheaf.Skyscraper.Adjunction
import TauCeti.CategoryTheory.Abelian.Exact

/-! # Flatness of sheaves of modules on ringed spaces -/

public section

open CategoryTheory Limits MonoidalCategory TopologicalSpace
open TauCeti.SheafOfModules PresheafOfModules
open scoped TensorProduct

universe u

namespace SheafOfModules

variable {X Y : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  (M : SheafOfModules.{u} (ringCatSheaf R))

private theorem injective_stalk_whiskerLeft_iff {N P : SheafOfModules.{u} (ringCatSheaf R)}
    (g : N ⟶ P) (x : X) :
    Function.Injective (stalkMapCommRing (S := R.obj) x (M ◁ g).val) ↔
      Function.Injective ((stalkMapCommRing (S := R.obj) x g.val).lTensor
        (↑(TopCat.Presheaf.stalk M.val.presheaf x))) := by
  let e := (tensorStalkEquivMonoidal R M N x).symm
  let d := (tensorStalkEquivMonoidal R M P x).symm
  have h : (stalkMapCommRing (S := R.obj) x (M ◁ g).val).comp e.toLinearMap =
      d.toLinearMap.comp ((stalkMapCommRing (S := R.obj) x g.val).lTensor
        (↑(TopCat.Presheaf.stalk M.val.presheaf x))) := by
    apply TensorProduct.ext'
    intro m n
    rw [← id_tensorHom]
    have ht := stalkMapCommRing_tensorHom_tensorStalkEquivMonoidal_symm_tmul R M N x
      (𝟙 M) g m n
    rw [SheafOfModules.id_val, stalkMapCommRing_id, LinearMap.id_apply] at ht
    exact ht
  refine (e.toEquiv.injective_comp _).symm.trans (Iff.trans ?_ (d.toEquiv.comp_injective _))
  exact iff_of_eq (congrArg Function.Injective (congrArg DFunLike.coe h))

/-- Tensoring with a sheaf is exact precisely when all its stalks are flat. -/
theorem preservesFiniteLimits_tensorLeft_iff_flat_stalk :
    PreservesFiniteLimits (tensorLeft M) ↔ ∀ x : X,
      Module.Flat ↑(TopCat.Presheaf.stalk R.obj x) ↑(TopCat.Presheaf.stalk M.val.presheaf x) := by
  constructor
  · intro h x
    apply Module.Flat.iff_lTensor_preserves_injective_linearMap.mpr
    intro N P _ _ _ _ g hg
    -- The skyscraper functor preserves injections. The stalk of the induced
    -- map is identified with the original injection by the adjunction counit.
    let f := ModuleCat.ofHom g
    have : Mono f := (ModuleCat.mono_iff_injective f).mpr hg
    let a := (skyscraperFunctor R x).map f
    have hi := (injective_stalk_whiskerLeft_iff M a x).mp
      ((mono_iff_forall_injective_stalkMapCommRing (M ◁ a)).mp ((tensorLeft M).map_mono a) x)
    let ε := (stalkSkyscraperAdjunction R x).counit
    let e := (asIso (ε.app (ModuleCat.of _ N))).toLinearEquiv
    let d := (asIso (ε.app (ModuleCat.of _ P))).toLinearEquiv
    have he : d.toLinearMap.comp (stalkMapCommRing (S := R.obj) x a.val) =
        g.comp e.toLinearMap :=
      congrArg ModuleCat.Hom.hom (ε.naturality f)
    let L := ↑(TopCat.Presheaf.stalk M.val.presheaf x)
    have hi' : Function.Injective ((g.comp e.toLinearMap).lTensor L) := by
      erw [← he, LinearMap.lTensor_comp]
      exact (d.lTensor L).injective.comp hi
    rw [LinearMap.lTensor_comp] at hi'
    exact ((e.lTensor L).toEquiv.injective_comp _).mp hi'
  · intro h
    have : (tensorLeft M).PreservesMonomorphisms := by
      constructor
      intro N P g hg
      rw [mono_iff_forall_injective_stalkMapCommRing] at hg ⊢
      exact fun x ↦ (injective_stalk_whiskerLeft_iff M g x).mpr
        (Module.Flat.iff_lTensor_preserves_injective_linearMap.mp (h x) _ (hg x))
    exact Functor.preservesFiniteLimits_of_preservesMonomorphisms _

/-- Arbitrary pullback of a flat sheaf of modules is flat. -/
theorem preservesFiniteLimits_tensorLeft_pullback_obj
    {S : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}} {f : Y ⟶ X}
    (φ : ringCatSheaf R ⟶
      ((Opens.map f).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf S))
    [hM : PreservesFiniteLimits (tensorLeft M)] :
    PreservesFiniteLimits (tensorLeft ((SheafOfModules.pullback φ).obj M)) := by
  apply (preservesFiniteLimits_tensorLeft_iff_flat_stalk _).mpr
  intro y
  let := stalkAlgebra φ y
  have := (preservesFiniteLimits_tensorLeft_iff_flat_stalk M).mp inferInstance (f y)
  exact Module.Flat.of_linearEquiv (pullbackStalkEquiv φ M y).symm

end SheafOfModules

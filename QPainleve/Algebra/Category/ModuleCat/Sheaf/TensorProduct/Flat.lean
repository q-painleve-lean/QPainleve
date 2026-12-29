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
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Skyscraper
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Stalk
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

private theorem skyscraperStalkEquiv_comp (x : X) (T : Type u) [AddCommGroup T]
    [Module ↑(TopCat.Presheaf.stalk R.obj x) T]
    (g : M ⟶ skyscraper R x T) :
    (skyscraperStalkEquiv R x T).toLinearMap.comp (stalkMapCommRing (S := R.obj) x g.val) =
      (skyscraperHomEquiv x T M).symm g := by
  ext s
  obtain ⟨U, hx, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf s
  exact (congrArg (skyscraperStalkEquiv R x T)
    (stalkMapCommRing_germ (S := R.obj) x g.val U hx m)).trans
    ((skyscraperStalkEquiv_germ (R := R) x T U hx (g.val.app _ m)).trans
      (skyscraperHomEquiv_symm_apply_germ x T M g U hx m).symm)

/-- Tensoring with a sheaf is exact precisely when all its stalks are flat. -/
theorem preservesFiniteLimits_tensorLeft_iff_flat_stalk :
    PreservesFiniteLimits (tensorLeft M) ↔ ∀ x : X,
      Module.Flat ↑(TopCat.Presheaf.stalk R.obj x) ↑(TopCat.Presheaf.stalk M.val.presheaf x) := by
  constructor
  · intro h x
    apply Module.Flat.iff_lTensor_preserves_injective_linearMap.mpr
    intro N P _ _ _ _ g hg
    -- Test exactness on the map of skyscrapers induced by the injection at x.
    let e := skyscraperStalkEquiv R x N
    let d := skyscraperStalkEquiv R x P
    let a := skyscraperHomEquiv x P (skyscraper R x N) (g.comp e.toLinearMap)
    have ha : Mono a := by
      constructor
      intro Z b c he
      apply (skyscraperHomEquiv x N Z).symm.injective
      rw [← skyscraperStalkEquiv_comp, ← skyscraperStalkEquiv_comp]
      change b ≫ skyscraperHomEquiv x P _ _ = c ≫ skyscraperHomEquiv x P _ _ at he
      rw [← skyscraperHomEquiv_naturality_left, ← skyscraperHomEquiv_naturality_left] at he
      have hh := (skyscraperHomEquiv x P Z).injective he
      exact LinearMap.ext fun s ↦ hg (DFunLike.congr_fun hh s)
    have hi := (injective_stalk_whiskerLeft_iff M a x).mp
      ((mono_iff_forall_injective_stalkMapCommRing (M ◁ a)).mp ((tensorLeft M).map_mono a) x)
    have he := skyscraperStalkEquiv_comp _ x P a
    rw [show (skyscraperHomEquiv x P _).symm a = g.comp e.toLinearMap from
      Equiv.symm_apply_apply _ _] at he
    let L := ↑(TopCat.Presheaf.stalk M.val.presheaf x)
    have hi' : Function.Injective ((g.comp e.toLinearMap).lTensor L) := by
      rw [← he, LinearMap.lTensor_comp]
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

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.LeftDerived
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.FlatBaseChange
import TauCeti.Algebra.Category.ModuleCat.AB

/-! # Derived extension of scalars and derived tensor products -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CochainComplex

universe u w w'

open TauCeti

namespace RingHom

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

/-- Extending scalars in the free cellular resolution gives a K-flat complex. -/
theorem isKFlat_extendScalars_kFlatResolutionFunctor_obj
    (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    IsKFlat ((complexBaseChange f).obj ((kFlatResolutionFunctor
      (forget (ModuleCat.{u} R) ⋙ ModuleCat.free R) (ModuleCat.adj R).counit).obj K)) := by
  have (X : ModuleCat.{u} R) : PreservesFiniteLimits (tensorLeft
      ((ModuleCat.extendScalars f).obj ((forget (ModuleCat.{u} R) ⋙ ModuleCat.free R).obj X))) :=
    (Module.Flat.iff_preservesFiniteLimits_tensorLeft _).mp
      (ModuleCat.flat_extendScalars f ((ModuleCat.free R).obj ((forget (ModuleCat R)).obj X)))
  rw [kFlatResolutionFunctor_obj]
  exact (ModuleCat.extendScalars f).isKFlat_map_kFlatResolution _ _ K

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} S)]

/-- Derived extension of scalars commutes with the derived tensor product. -/
def derivedExtendScalarsTensorIso :
    derivedTensor (ModuleCat R) ⋙ (Functor.whiskeringRight _ _ _).obj (derivedExtendScalars f) ≅
      (((Functor.whiskeringLeft₂ (DerivedCategory (ModuleCat S))).obj
        (derivedExtendScalars f)).obj (derivedExtendScalars f)).obj
          (derivedTensor (ModuleCat S)) := by
  let F := ModuleCat.extendScalars.{u} f
  let G := derivedExtendScalars f
  let α := derivedExtendScalarsCounit f
  have hα (P : CochainComplex (ModuleCat.{u} R) ℤ) [P.IsKFlat] : IsIso (α.app P) :=
    inferInstanceAs (IsIso ((derivedExtendScalarsCounit f).app P))
  have := G.isIso_leftDerivedTensorComparison_of_exists_quasiIso_isKFlat_map
    α F.mapCochainTensorCurriedIso.hom hα fun X ↦
      ⟨_, (kFlatResolutionNatTrans (forget (ModuleCat.{u} R) ⋙ ModuleCat.free R)
        (ModuleCat.adj R).counit).app X, inferInstance, hα _,
        isKFlat_extendScalars_kFlatResolutionFunctor_obj f X, fun _ _ ↦
          ⟨hα _, inferInstance⟩⟩
  exact (asIso (G.leftDerivedTensorComparison α F.mapCochainTensorCurriedIso.hom hα)).symm

/-- The inverse is the comparison induced by the monoidal structure on scalar extension. -/
@[simp] theorem derivedExtendScalarsTensorIso_inv :
    (derivedExtendScalarsTensorIso f).inv =
      (derivedExtendScalars f).leftDerivedTensorComparison (derivedExtendScalarsCounit f)
        (ModuleCat.extendScalars f).mapCochainTensorCurriedIso.hom
        (fun _ _ ↦ inferInstance) := by
  unfold derivedExtendScalarsTensorIso
  rfl

/-- Flat base change commutes with derived tensoring by a module in any single degree. -/
def derivedExtendScalarsTensorSingleIso [PreservesFiniteLimits (ModuleCat.extendScalars.{u} f)]
    (K : DerivedCategory (ModuleCat.{u} R)) (M : ModuleCat.{u} R) (i : ℤ) :
    (derivedExtendScalars f).obj (((derivedTensor (ModuleCat R)).obj K).obj
      ((DerivedCategory.singleFunctor (ModuleCat R) i).obj M)) ≅
      ((derivedTensor (ModuleCat S)).obj ((derivedExtendScalars f).obj K)).obj
        ((DerivedCategory.singleFunctor (ModuleCat S) i).obj ((ModuleCat.extendScalars f).obj M)) :=
  ((derivedExtendScalarsTensorIso f).app K).app _ ≪≫
    ((derivedTensor (ModuleCat S)).obj ((derivedExtendScalars f).obj K)).mapIso
      ((derivedExtendScalarsIsoMapDerivedCategory f).app _ ≪≫
        ((ModuleCat.extendScalars f).mapDerivedCategorySingleFunctor i).app M)

variable [PreservesFiniteLimits (ModuleCat.extendScalars.{u} f)]
    (K : DerivedCategory (ModuleCat.{u} R)) (M : ModuleCat.{u} R) (i : ℤ)

local notation "X" => Functor.obj (DerivedCategory.singleFunctor (ModuleCat R) i) M
local notation "T" => Functor.obj (derivedTensor (ModuleCat S))
  (Functor.obj (derivedExtendScalars f) K)

@[simp] theorem derivedExtendScalarsTensorSingleIso_hom :
    (f.derivedExtendScalarsTensorSingleIso K M i).hom =
      (f.derivedExtendScalarsTensorIso.hom.app K).app (X) ≫
        (T).map (f.derivedExtendScalarsIsoMapDerivedCategory.hom.app (X) ≫
          ((ModuleCat.extendScalars f).mapDerivedCategorySingleFunctor i).hom.app M) := by
  rfl

@[simp] theorem derivedExtendScalarsTensorSingleIso_inv :
    (f.derivedExtendScalarsTensorSingleIso K M i).inv =
      (T).map (((ModuleCat.extendScalars f).mapDerivedCategorySingleFunctor i).inv.app M ≫
        f.derivedExtendScalarsIsoMapDerivedCategory.inv.app (X)) ≫
          (f.derivedExtendScalarsTensorIso.inv.app K).app (X) := by
  rfl

end RingHom

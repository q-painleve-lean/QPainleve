/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Linear
public import TauCeti.Algebra.Homology.DerivedCategory.Adjunction
public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.ResidueField
public import QPainleve.CategoryTheory.Adjunction.Additive

/-! # Derived maps to residue field skyscrapers -/

public noncomputable section

open CategoryTheory Limits DerivedCategory

universe u w w'

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (x : X) [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk x))]

local notation "Rx" => X.presheaf.stalk x
local notation "κ" => X.residueField x
local notation "κx" =>
  Functor.obj (ModuleCat.restrictScalars (IsLocalRing.residue Rx)) (ModuleCat.of κ κ)

/-- The skyscraper with value the residue field in degree `i` represents the usual
point sheaf in that degree. -/
def singleSkyscraperResidueFieldIso (i : ℤ) :
    (singleFunctor X.Modules i).obj (skyscraperResidueField x) ≅
      (linearSkyscraperFunctor x).mapDerivedCategory.obj
        ((singleFunctor (ModuleCat Rx) i).obj κx) :=
  (singleFunctor X.Modules i).mapIso (skyscraperResidueFieldIsoSkyscraper x ≪≫
    eqToIso (SheafOfModules.skyscraperFunctor_obj X.sheaf x κx).symm) ≪≫
    (((linearSkyscraperFunctor x).mapDerivedCategorySingleFunctor i).app κx).symm

/-- The forward comparison in degree `i` is induced by the residue-field sheaf comparison. -/
@[simp] theorem singleSkyscraperResidueFieldIso_hom (i : ℤ) :
    (singleSkyscraperResidueFieldIso x i).hom =
      (singleFunctor X.Modules i).map ((skyscraperResidueFieldIsoSkyscraper x).hom ≫
        eqToHom (SheafOfModules.skyscraperFunctor_obj X.sheaf x κx).symm) ≫
      ((linearSkyscraperFunctor x).mapDerivedCategorySingleFunctor i).inv.app κx :=
  (rfl)

/-- The inverse comparison in degree `i` uses the inverse residue-field sheaf comparison. -/
@[simp] theorem singleSkyscraperResidueFieldIso_inv (i : ℤ) :
    (singleSkyscraperResidueFieldIso x i).inv =
      ((linearSkyscraperFunctor x).mapDerivedCategorySingleFunctor i).hom.app κx ≫
      (singleFunctor X.Modules i).map (eqToHom (SheafOfModules.skyscraperFunctor_obj X.sheaf x κx) ≫
        (skyscraperResidueFieldIsoSkyscraper x).inv) :=
  (rfl)

/-- Maps to the point sheaf are maps of derived stalks to the residue field. -/
def homToSkyscraperResidueFieldAddEquiv (K : DerivedCategory X.Modules) (i : ℤ) :
    (K ⟶ (singleFunctor X.Modules i).obj (skyscraperResidueField x)) ≃+
      ((linearStalkFunctor x).mapDerivedCategory.obj K ⟶
        (singleFunctor (ModuleCat Rx) i).obj κx) :=
  (linearStalkSkyscraperAdjunction x).mapDerivedCategory.homAddEquivOfIso K
    (singleSkyscraperResidueFieldIso x i)

@[simp] theorem homToSkyscraperResidueFieldAddEquiv_apply (K : DerivedCategory X.Modules)
    (i : ℤ) (f : K ⟶ (singleFunctor X.Modules i).obj (skyscraperResidueField x)) :
    homToSkyscraperResidueFieldAddEquiv x K i f =
      (linearStalkFunctor x).mapDerivedCategory.map
        (f ≫ (singleSkyscraperResidueFieldIso x i).hom) ≫
        (linearStalkSkyscraperAdjunction x).mapDerivedCategory.counit.app
          ((singleFunctor (ModuleCat Rx) i).obj κx) :=
  Adjunction.homAddEquivOfIso_apply _ _ _ _

@[simp] theorem homToSkyscraperResidueFieldAddEquiv_symm_apply (K : DerivedCategory X.Modules)
    (i : ℤ) (g : (linearStalkFunctor x).mapDerivedCategory.obj K ⟶
      (singleFunctor (ModuleCat Rx) i).obj κx) :
    (homToSkyscraperResidueFieldAddEquiv x K i).symm g =
      (linearStalkSkyscraperAdjunction x).mapDerivedCategory.unit.app K ≫
        (linearSkyscraperFunctor x).mapDerivedCategory.map g ≫
        (singleSkyscraperResidueFieldIso x i).inv :=
  Adjunction.homAddEquivOfIso_symm_apply _ _ _ _

/-- Precomposition on the sheaf side corresponds to precomposition on derived stalks. -/
theorem homToSkyscraperResidueFieldAddEquiv_naturality {K L : DerivedCategory X.Modules}
    (i : ℤ) (g : K ⟶ L) (f : L ⟶ (singleFunctor X.Modules i).obj (skyscraperResidueField x)) :
    homToSkyscraperResidueFieldAddEquiv x K i (g ≫ f) =
      (linearStalkFunctor x).mapDerivedCategory.map g ≫
        homToSkyscraperResidueFieldAddEquiv x L i f := by
  simp [Functor.map_comp]

/-- Vanishing of maps to a shifted residue field skyscraper is a stalk-local condition. -/
theorem subsingleton_hom_skyscraperResidueField_shift_iff
    (K : DerivedCategory X.Modules) (n : ℤ) :
    Subsingleton (K ⟶ ((singleFunctor X.Modules 0).obj (skyscraperResidueField x))⟦n⟧) ↔
      Subsingleton ((linearStalkFunctor x).mapDerivedCategory.obj K ⟶
        ((singleFunctor (ModuleCat Rx) 0).obj κx)⟦n⟧) := by
  let e := ((singleFunctors X.Modules).shiftIso n (-n) 0 (by lia)).app (skyscraperResidueField x)
  let d := ((singleFunctors (ModuleCat Rx)).shiftIso n (-n) 0 (by lia)).app κx
  exact e.homToEquiv.subsingleton_congr.trans
    ((homToSkyscraperResidueFieldAddEquiv x K (-n)).toEquiv.subsingleton_congr.trans
      d.symm.homToEquiv.subsingleton_congr)

end AlgebraicGeometry.Scheme.Modules

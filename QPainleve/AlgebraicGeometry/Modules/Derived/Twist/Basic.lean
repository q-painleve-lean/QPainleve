/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality

/-! # Tensoring by a section on the derived category of sheaves -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory DerivedCategory

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (N : X.Modules) (s : 𝟙_ X.Modules ⟶ N)
    [PreservesFiniteLimits (tensorLeft N)] [HasDerivedCategory.{w} X.Modules]
    (K : DerivedCategory X.Modules)

/-- Multiplication by a section on the unbounded derived category. -/
def derivedTwistBySection :
    𝟭 (DerivedCategory X.Modules) ⟶ (tensorLeft N).mapDerivedCategory :=
  (Functor.mapDerivedCategoryIdIso X.Modules).inv ≫
    NatTrans.mapDerivedCategory (twistBySection N s)

instance : NatTrans.CommShift (derivedTwistBySection N s) ℤ := by
  unfold derivedTwistBySection
  infer_instance

@[reassoc]
lemma derivedTwistBySection_app :
    (derivedTwistBySection N s).app K =
      (Functor.mapDerivedCategoryIdIso X.Modules).inv.app K ≫
        (NatTrans.mapDerivedCategory (twistBySection N s)).app K := by rfl

/-- On a sheaf placed in any single degree, the derived action is the ordinary
section map placed in that degree. -/
@[reassoc (attr := simp)]
lemma derivedTwistBySection_app_singleFunctor_obj (M : X.Modules) (j : ℤ) :
    (derivedTwistBySection N s).app ((singleFunctor _ j).obj M) ≫
        ((tensorLeft N).mapDerivedCategorySingleFunctor j).hom.app M =
      (singleFunctor _ j).map ((twistBySection N s).app M) := by
  erw [derivedTwistBySection_app, Category.assoc,
    NatTrans.mapDerivedCategory_app_singleFunctor_obj_assoc, Iso.inv_hom_id_app, Category.comp_id,
    ← Functor.mapDerivedCategoryIdIso_hom_app_singleFunctor_obj', Iso.inv_hom_id_app_assoc]

end AlgebraicGeometry.Scheme.Modules

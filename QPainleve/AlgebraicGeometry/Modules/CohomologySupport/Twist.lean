/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Basic
public import QPainleve.AlgebraicGeometry.Modules.Tensor.Stalk.Linear
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

/-! # Cutting cohomology support by a section -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Pretriangulated DerivedCategory

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (x : X) (N : X.Modules)

variable (s : 𝟙_ X.Modules ⟶ N)

variable [PreservesFiniteLimits (tensorLeft N)] [HasDerivedCategory.{w} X.Modules]
    (K : DerivedCategory X.Modules)

private lemma isIso_stalk_mapDerivedCategory_twistBySection
    [HasDerivedCategory (ModuleCat.{u} (X.presheaf.stalk x))]
    (h : IsIso ((linearStalkFunctor x).map s) ∨ x ∉ cohomologySupport K) :
    IsIso ((linearStalkFunctor x).mapDerivedCategory.map
      ((NatTrans.mapDerivedCategory (twistBySection N s)).app K)) := by
  rw [DerivedCategory.isIso_iff]
  intro i
  apply (NatIso.isIso_map_iff
    ((linearStalkFunctor x).mapDerivedCategoryCompHomologyFunctorIso i)
    ((NatTrans.mapDerivedCategory (twistBySection N s)).app K)).mpr
  simp only [Functor.comp_map]
  rw [← isIso_comp_right_iff _ ((linearStalkFunctor x).map
    (((tensorLeft N).mapDerivedCategoryCompHomologyFunctorIso i).hom.app K)),
    ← Functor.map_comp, NatTrans.homologyFunctor_map_mapDerivedCategory_app, Functor.map_comp,
    isIso_comp_left_iff]
  apply isIso_linearStalkFunctor_map_twistBySection_app
  apply h.imp_right
  intro hx
  rw [notMem_cohomologySupport_iff, Functor.isZero_mapDerivedCategory_obj_iff] at hx
  exact hx i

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

/-- For an unbounded complex, the cone of tensoring by a section is
supported on the original cohomology support outside the invertibility locus of the section. -/
theorem cohomologySupport_obj₃_subset_of_derivedTwistBySection
    {Z : DerivedCategory X.Modules} {g : (tensorLeft N).mapDerivedCategory.obj K ⟶ Z}
    {δ : Z ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((derivedTwistBySection N s).app K) g δ ∈ distTriang _) :
    cohomologySupport Z ⊆ cohomologySupport K \ {x | IsIso ((linearStalkFunctor x).map s)} := by
  intro x hx
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
  by_contra ht
  apply (notMem_cohomologySupport_obj₃_iff hT x).mpr _ hx
  simp only [Triangle.mk_mor₁, derivedTwistBySection_app, Functor.map_comp,
    isIso_comp_left_iff]
  apply isIso_stalk_mapDerivedCategory_twistBySection
  change ¬ (_ ∧ ¬ _) at ht
  tauto

end AlgebraicGeometry.Scheme.Modules

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ExactFunctor.Isomorphism
public import QPainleve.AlgebraicGeometry.Modules.Derived.Twist.Basic
public import QPainleve.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-! # Tensoring a derived object by a section of a flat sheaf -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory.MonoidalCategory TauCeti.AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

variable [HasDerivedCategory.{v} X.Modules]

section

variable (N : X.Modules) [PreservesFiniteLimits (tensorRight N)]

/-- The transformation on the derived category induced by a section of a flat sheaf. -/
def derivedTensorWithSection (s : Γ(N, ⊤)) :
    𝟭 (DerivedCategory X.Modules) ⟶ (tensorRight N).mapDerivedCategory :=
  (Functor.mapDerivedCategoryIdIso X.Modules).inv ≫
    NatTrans.mapDerivedCategory (tensorWithSectionNatTrans s)

variable (s : Γ(N, ⊤)) (K : DerivedCategory X.Modules)

instance : NatTrans.CommShift (derivedTensorWithSection N s) ℤ := by
  unfold derivedTensorWithSection
  infer_instance

@[reassoc] theorem derivedTensorWithSection_app :
    (derivedTensorWithSection N s).app K =
      (Functor.mapDerivedCategoryIdIso X.Modules).inv.app K ≫
        (NatTrans.mapDerivedCategory (tensorWithSectionNatTrans s)).app K := by rfl

/-- On a sheaf placed in any single degree, the derived action is the ordinary
section map placed in that degree. -/
@[reassoc (attr := simp)]
lemma derivedTensorWithSection_app_singleFunctor_obj (M : X.Modules) (j : ℤ) :
    (derivedTensorWithSection N s).app ((singleFunctor _ j).obj M) ≫
        ((tensorRight N).mapDerivedCategorySingleFunctor j).hom.app M =
      (singleFunctor _ j).map (M.tensorWithSection s) := by
  erw [derivedTensorWithSection_app, Category.assoc,
    NatTrans.mapDerivedCategory_app_singleFunctor_obj_assoc, Iso.inv_hom_id_app, Category.comp_id,
    ← Functor.mapDerivedCategoryIdIso_hom_app_singleFunctor_obj', Iso.inv_hom_id_app_assoc,
    tensorWithSectionNatTrans_app]

/-- The section acts invertibly on a complex precisely when it does so on each
cohomology sheaf. -/
theorem isIso_derivedTensorWithSection_app_iff :
    IsIso ((derivedTensorWithSection N s).app K) ↔
      ∀ n : ℤ, IsIso (((homologyFunctor X.Modules n).obj K).tensorWithSection s) := by
  rw [derivedTensorWithSection_app, isIso_comp_left_iff]
  simpa only [tensorWithSectionNatTrans_app] using
    NatTrans.isIso_mapDerivedCategory_app_iff (tensorWithSectionNatTrans s) K

end

variable (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) (K : DerivedCategory X.Modules)

/-- The transformation is invertible over any open where the section generates. -/
theorem isIso_derivedRestrict_map_derivedTensorWithSection_app
    {U : X.Opens} [HasDerivedCategory.{w} U.toScheme.Modules]
    (hU : U ≤ L.obj.nonvanishingLocus s) :
    IsIso (U.ι.derivedRestrict.map ((derivedTensorWithSection L.obj s).app K)) := by
  rw [derivedTensorWithSection_app, CategoryTheory.Functor.map_comp,
    isIso_comp_left_iff]
  refine (NatTrans.isIso_map_mapDerivedCategory_app_iff _ (restrictFunctor U.ι) K).mpr ?_
  intro n
  rw [tensorWithSectionNatTrans_app]
  exact isIso_restrictFunctor_map_of_isIso_app _ U fun V hV ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (bijective_tensorWithSection_app _ s (hV.trans hU))

end AlgebraicGeometry.Scheme.Modules

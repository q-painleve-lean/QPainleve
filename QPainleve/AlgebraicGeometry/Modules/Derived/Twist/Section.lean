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

/-! # Tensoring a derived object by a line bundle section -/

public noncomputable section

open CategoryTheory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory.MonoidalCategory TauCeti.AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

variable [HasDerivedCategory.{v} X.Modules] (L : InvertibleSheaf X)

/-- The transformation on the derived category induced by a line bundle section. -/
def derivedTensorWithSection (s : Γ(L.obj, ⊤)) :
    𝟭 (DerivedCategory X.Modules) ⟶ derivedTensorRight L :=
  (Functor.mapDerivedCategoryIdIso X.Modules).inv ≫
    NatTrans.mapDerivedCategory (tensorWithSectionNatTrans s)

variable (s : Γ(L.obj, ⊤)) (K : DerivedCategory X.Modules)

@[reassoc, simp] theorem derivedTensorWithSection_app :
    (derivedTensorWithSection L s).app K =
      (Functor.mapDerivedCategoryIdIso X.Modules).inv.app K ≫
        (NatTrans.mapDerivedCategory (tensorWithSectionNatTrans s)).app K := by rfl

/-- The section acts invertibly on a complex precisely when it does so on each
cohomology sheaf. -/
theorem isIso_derivedTensorWithSection_app_iff :
    IsIso ((derivedTensorWithSection L s).app K) ↔
      ∀ n : ℤ, IsIso (((homologyFunctor X.Modules n).obj K).tensorWithSection s) := by
  rw [derivedTensorWithSection_app, isIso_comp_left_iff]
  simpa only [tensorWithSectionNatTrans_app] using
    NatTrans.isIso_mapDerivedCategory_app_iff (tensorWithSectionNatTrans s) K

/-- The transformation is invertible over any open where the section generates. -/
theorem isIso_derivedRestrict_map_derivedTensorWithSection_app
    {U : X.Opens} [HasDerivedCategory.{w} U.toScheme.Modules]
    (hU : U ≤ L.obj.nonvanishingLocus s) :
    IsIso (U.ι.derivedRestrict.map ((derivedTensorWithSection L s).app K)) := by
  rw [derivedTensorWithSection_app, CategoryTheory.Functor.map_comp,
    isIso_comp_left_iff]
  refine (NatTrans.isIso_map_mapDerivedCategory_app_iff _ (restrictFunctor U.ι) K).mpr ?_
  intro n
  rw [tensorWithSectionNatTrans_app]
  exact isIso_restrictFunctor_map_of_isIso_app _ U fun V hV ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (bijective_tensorWithSection_app _ s (hV.trans hU))

end AlgebraicGeometry.Scheme.Modules

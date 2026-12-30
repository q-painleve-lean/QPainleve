/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Basic
public import QPainleve.AlgebraicGeometry.Modules.Derived.Twist.LeftSection
public import QPainleve.AlgebraicGeometry.Modules.Tensor.Stalk.Linear
import QPainleve.Algebra.Homology.DerivedCategory.ExactFunctor.Isomorphism

/-! # Cutting cohomology support by a section -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Pretriangulated DerivedCategory

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (x : X) (N : X.Modules)

variable (s : 𝟙_ X.Modules ⟶ N)

variable [PreservesFiniteLimits (tensorLeft N)] [HasDerivedCategory.{w} X.Modules]
    (K : DerivedCategory X.Modules)

/-- The derived section map is invertible on a stalk wherever the section is a frame
or the complex has vanishing stalk cohomology. -/
theorem isIso_linearStalkFunctor_mapDerivedCategory_map_derivedTwistBySection_app
    [HasDerivedCategory (ModuleCat.{u} (X.presheaf.stalk x))]
    (h : IsIso ((linearStalkFunctor x).map s) ∨ x ∉ cohomologySupport K) :
    IsIso ((linearStalkFunctor x).mapDerivedCategory.map
      ((derivedTwistBySection N s).app K)) := by
  rw [derivedTwistBySection_app, Functor.map_comp, isIso_comp_left_iff]
  refine (NatTrans.isIso_map_mapDerivedCategory_app_iff
    (twistBySection N s) (linearStalkFunctor x) K).mpr ?_
  intro i
  apply isIso_linearStalkFunctor_map_twistBySection_app
  apply h.imp_right
  intro hx
  rw [notMem_cohomologySupport_iff, Functor.isZero_mapDerivedCategory_obj_iff] at hx
  exact hx i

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
  apply isIso_linearStalkFunctor_mapDerivedCategory_map_derivedTwistBySection_app
  change ¬ (_ ∧ ¬ _) at ht
  tauto

end AlgebraicGeometry.Scheme.Modules

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Basic
public import QPainleve.AlgebraicGeometry.Modules.Derived.Twist.Section
public import QPainleve.AlgebraicGeometry.Modules.Tensor.Stalk.Linear

/-! # Cutting cohomology support by a section -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Pretriangulated DerivedCategory

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (x : X) (N : X.Modules)

variable (s : Γ(N, ⊤))

variable [PreservesFiniteLimits (tensorRight N)] [HasDerivedCategory.{w} X.Modules]
    (K : DerivedCategory X.Modules)

/-- The derived section map is invertible on a stalk wherever the section is a frame
or the complex has vanishing stalk cohomology. -/
theorem isIso_linearStalkFunctor_mapDerivedCategory_map_derivedTensorWithSection_app
    [HasDerivedCategory (ModuleCat.{u} (X.presheaf.stalk x))]
    (h : IsIso ((linearStalkFunctor x).map (N.unitHomEquivTop.symm s)) ∨
      x ∉ cohomologySupport K) :
    IsIso ((linearStalkFunctor x).mapDerivedCategory.map
      ((derivedTensorWithSection N s).app K)) := by
  rw [derivedTensorWithSection_app, Functor.map_comp, isIso_comp_left_iff]
  refine (NatTrans.isIso_map_mapDerivedCategory_app_iff
    (tensorWithSectionNatTrans s) (linearStalkFunctor x) K).mpr ?_
  intro i
  rw [tensorWithSectionNatTrans_app]
  apply isIso_linearStalkFunctor_map_tensorWithSection
  apply h.imp_right
  intro hx
  rw [notMem_cohomologySupport_iff, Functor.isZero_mapDerivedCategory_obj_iff] at hx
  exact hx i

/-- For an unbounded complex, the cone of tensoring by a section is
supported on the original cohomology support outside the invertibility locus of the section. -/
theorem cohomologySupport_obj₃_subset_of_derivedTensorWithSection
    {Z : DerivedCategory X.Modules} {g : (tensorRight N).mapDerivedCategory.obj K ⟶ Z}
    {δ : Z ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((derivedTensorWithSection N s).app K) g δ ∈ distTriang _) :
    cohomologySupport Z ⊆ cohomologySupport K \
      {x | IsIso ((linearStalkFunctor x).map (N.unitHomEquivTop.symm s))} := by
  intro x hx
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
  by_contra ht
  apply (notMem_cohomologySupport_obj₃_iff hT x).mpr _ hx
  apply isIso_linearStalkFunctor_mapDerivedCategory_map_derivedTensorWithSection_app
  change ¬ (_ ∧ ¬ _) at ht
  tauto

end AlgebraicGeometry.Scheme.Modules

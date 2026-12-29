/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
import QPainleve.Algebra.Homology.DerivedCategory.BoundedTerms
import Mathlib.Algebra.Category.ModuleCat.Products
import TauCeti.Algebra.Category.ModuleCat.Generator

/-! # Generation of perfect complexes by the regular module -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe w u

namespace CategoryTheory.ObjectProperty

variable {R : Type u} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- A thick subcategory containing the regular module in degree zero
contains every perfect complex. -/
theorem prop_of_isPerfect (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R)))
    [P.IsTriangulated] [P.IsStableUnderRetracts]
    (hR : P ((singleFunctor (ModuleCat R) 0).obj (ModuleCat.of R R)))
    {K : DerivedCategory (ModuleCat.{u} R)} (hK : TauCeti.DerivedDeRham.IsPerfect R K) : P K := by
  obtain ⟨L, a, b, ha, hb, hf, hp, ⟨e⟩⟩ := (DerivedCategory.isPerfect_iff K).mp hK
  have hL := (CochainComplex.bounded_iff _ _).mpr ⟨a, b, ha, hb⟩
  refine P.prop_of_iso e (P.prop_Q_obj_of_bounded hL fun i ↦ ?_)
  -- Every term is a retract of a finite product of copies of the regular module.
  let S := P.inverseImage (singleFunctor (ModuleCat R) 0)
  obtain ⟨n, ⟨r⟩⟩ := ModuleCat.exists_retract_pi_of_projective (L.X i)
  let f := fun _ : Fin n ↦ ModuleCat.of R R
  have : S.IsClosedUnderFiniteProducts := ⟨fun _ _ ↦ inferInstance⟩
  exact S.prop_of_retract r (S.prop_of_isLimit_fan (ModuleCat.productConeIsLimit f) fun _ ↦ hR)

end CategoryTheory.ObjectProperty

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Product

/-!
# Disjoint supports of finite products of ideal sheaves

A closed subscheme avoids the support of a finite product of ideals if it
avoids the support of every selected factor.
-/

public section

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} {ι : Type*}

/-- If an ideal has disjoint support from every factor of a finite product,
it has disjoint support from the product. -/
theorem disjoint_support_prod_of_forall (I : X.IdealSheafData) {t : Finset ι}
    (K : ι → X.IdealSheafData)
    (hd : ∀ i ∈ t, Disjoint (I.support : Set X) (K i).support) :
    Disjoint (I.support : Set X) (∏ i ∈ t, K i).support := by
  rw [support_finset_prod, TopologicalSpace.Closeds.coe_finset_sup]
  exact Finset.disjoint_sup_right.mpr fun i hi ↦ hd i hi

end AlgebraicGeometry.Scheme.IdealSheafData

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.IsoLocus

/-! # Isomorphism locus of the connecting morphism -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory

universe u w w' w''

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    {T : Triangle (DerivedCategory X.Modules)}

/-- The connecting map is invertible over precisely the base points whose
fibre misses the support of the middle vertex. -/
theorem derivedIsoLocus_mor₃ {S : Scheme.{u}} (f : X ⟶ S) (hT : T ∈ distTriang _) :
    derivedIsoLocus f T.mor₃ = (f '' cohomologySupport T.obj₂)ᶜ := by
  have h : derivedIsoLocus f T.mor₃ =
      (f '' cohomologySupport (T.obj₂⟦(1 : ℤ)⟧))ᶜ :=
    derivedIsoLocus_eq_compl_image f (rot_of_distTriang _ (rot_of_distTriang _ hT))
  rwa [cohomologySupport_shift] at h

/-- Test the support condition along an arbitrary subset by the connecting map. -/
theorem subset_derivedIsoLocus_mor₃_iff (hT : T ∈ distTriang _) (D : Set X) :
    D ⊆ derivedIsoLocus (𝟙 X) T.mor₃ ↔ Disjoint D (cohomologySupport T.obj₂) := by
  rw [derivedIsoLocus_mor₃ _ hT]
  change D ⊆ (id '' cohomologySupport T.obj₂)ᶜ ↔ _
  rw [Set.image_id, Set.subset_compl_iff_disjoint_right]

end AlgebraicGeometry.Scheme.Modules

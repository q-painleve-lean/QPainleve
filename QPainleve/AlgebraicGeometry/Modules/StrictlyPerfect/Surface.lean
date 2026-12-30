/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.Boundaries
public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.ProjectiveDimension

/-! # Testing vector bundle boundaries on smooth surfaces -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect

variable {X : Scheme.{u}}
variable (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
    {K : CochainComplex X.Modules ℤ}

include k in
/-- Pointwise test for the vector bundle boundaries on a smooth surface.
It is enough to test ordinary maps into the individual cohomology sheaves. -/
theorem isFiniteLocallyFree_boundaries_iff_subsingleton_hom_skyscraperResidueField
    (h : isStrictlyPerfect X K) :
    (∀ i, isFiniteLocallyFree X (kernel (K.homologyπ i))) ↔
      ∀ (i : ℤ) (x : X), IsClosed ({x} : Set X) →
        Subsingleton (skyscraperResidueField x ⟶ K.homology i) := by
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  rw [h.isFiniteLocallyFree_boundaries_iff]
  refine forall_congr' fun i ↦ ?_
  have := h.isFinitePresentation_homology i
  exact stalk_hasProjectiveDimensionLE_one_iff_subsingleton_hom_skyscraperResidueField k _

end AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect

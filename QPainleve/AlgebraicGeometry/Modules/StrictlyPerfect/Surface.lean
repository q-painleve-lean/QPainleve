/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.TorsionDivisor
public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.ProjectiveDimension
public import QPainleve.AlgebraicGeometry.Morphisms.Smooth.Factorial

/-! # The determinant comparison on a smooth surface -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect

variable {X : Scheme.{u}}
variable (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
    {K : CochainComplex X.Modules ℤ}

include k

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

universe w

/-- On a smooth integral surface the determinant computes the class of the
alternating cycle for torsion cohomology without point subobjects. -/
theorem derivedTorsionClass_eq_determinantClass_of_subsingleton_hom_skyscraperResidueField
    [IsIntegral X] [IsNoetherian X] [HasDerivedCategory.{w} X.Modules]
    (h : isStrictlyPerfect X K)
    (ht : ∀ i, genericPoint X ∉ (K.homology i).stalkSupport)
    (hp : ∀ (i : ℤ) (x : X), IsClosed ({x} : Set X) →
      Subsingleton (skyscraperResidueField x ⟶ K.homology i)) :
    letI := (X ↘ Spec (.of k)).uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two
    DerivedCategory.derivedTorsionClass (DerivedCategory.Q.obj K) =
      Additive.ofMul h.determinantClass :=
  letI := (X ↘ Spec (.of k)).uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two
  h.derivedTorsionClass_eq_determinantClass_of_boundaries
    ((h.isFiniteLocallyFree_boundaries_iff_subsingleton_hom_skyscraperResidueField k).mpr hp) ht

end AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect

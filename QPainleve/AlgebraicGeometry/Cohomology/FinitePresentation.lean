/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import Mathlib.Algebra.Module.FinitePresentation

/-! # Finite presentation from the cohomology exact sequence -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (q : ℕ)

include hS in
/-- If the kernel has no cohomology in the next degree, finite
generation for the kernel and finite presentation for the middle
term give finite presentation for the quotient, all in degree `q`. -/
theorem finitePresentation_cohomology_X₃_of_subsingleton_X₁
    (h₁ : Module.Finite R (Cohomology S.X₁ q))
    (h₂ : Module.FinitePresentation R (Cohomology S.X₂ q))
    (h : Subsingleton (Cohomology S.X₁ (q + 1))) :
    Module.FinitePresentation R (Cohomology S.X₃ q) := by
  apply Module.finitePresentation_of_surjective (cohomologyMapBaseLinear R X S.g q)
  · rw [coe_cohomologyMapBaseLinear]
    exact cohomologyMap_surjective hS q _ rfl h
  · rw [(exact_cohomologyMapBaseLinear_cohomologyMapBaseLinear R X hS q).linearMap_ker_eq]
    exact Submodule.fg_range _

include hS in
/-- When the connecting map identifies cohomology of the quotient
with the kernel of a surjection onto a projective module, it inherits
finite presentation from cohomology of the first term. -/
theorem finitePresentation_cohomology_X₃_of_projective_X₂
    (h₁ : Module.FinitePresentation R (Cohomology S.X₁ (q + 1)))
    (hp : Module.Projective R (Cohomology S.X₂ (q + 1)))
    (h₂ : Subsingleton (Cohomology S.X₂ q)) (h₃ : Subsingleton (Cohomology S.X₃ (q + 1))) :
    Module.FinitePresentation R (Cohomology S.X₃ q) := by
  refine Module.finitePresentation_of_projective_of_exact (cohomologyδBaseLinear R X hS q _ rfl)
    (cohomologyMapBaseLinear R X S.f _) ?_ ?_
    (exact_cohomologyδBaseLinear_cohomologyMapBaseLinear R X hS q _ rfl)
  · exact (LinearMap.injective_iff_eq_zero_of_exact
      (exact_cohomologyMapBaseLinear_cohomologyδBaseLinear R X hS q)).mpr (Subsingleton.elim _ _)
  · exact (LinearMap.surjective_iff_eq_zero_of_exact
      (exact_cohomologyMapBaseLinear_cohomologyMapBaseLinear R X hS _)).mpr (Subsingleton.elim _ _)

end AlgebraicGeometry.Scheme.Modules

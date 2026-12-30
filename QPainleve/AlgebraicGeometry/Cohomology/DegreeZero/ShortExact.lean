/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.DegreeZero.Basic
import QPainleve.AlgebraicGeometry.Cohomology.LongExactSequence

/-! # Degree-zero cohomology in short exact sequences -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules.HasCohomologyInDegreeZero

universe u

variable {X : Scheme.{u}} {k : Type u} [CommRing k] [X.Over (Spec (.of k))]
    {S : ShortComplex X.Modules} {d : ℕ}

/-- An acyclic kernel lets the quotient compute the cohomology of the middle term. -/
theorem of_shortExact_of_subsingleton_left (hS : S.ShortExact)
    (hl : ∀ n : ℕ, Subsingleton (Cohomology S.X₁ n))
    (hr : HasCohomologyInDegreeZero k S.X₃ d) :
    HasCohomologyInDegreeZero k S.X₂ d := by
  refine hr.of_equiv fun n ↦ ⟨LinearEquiv.ofBijective (cohomologyMapBaseLinear k X S.g n) ?_⟩
  rw [coe_cohomologyMapBaseLinear]
  exact bijective_cohomologyMap_of_subsingleton_kernel hS n (hl n) (hl (n + 1))

/-- An acyclic quotient lets the kernel compute the cohomology of the middle term. -/
theorem of_shortExact_of_subsingleton_right (hS : S.ShortExact)
    (hl : HasCohomologyInDegreeZero k S.X₁ d)
    (hr : ∀ n : ℕ, Subsingleton (Cohomology S.X₃ n)) :
    HasCohomologyInDegreeZero k S.X₂ d := by
  refine hl.of_equiv fun n ↦ ⟨(LinearEquiv.ofBijective (cohomologyMapBaseLinear k X S.f n) ?_).symm⟩
  rw [coe_cohomologyMapBaseLinear]
  exact bijective_cohomologyMap_of_subsingleton_quotient hS n (hr n) (fun _ ↦ hr (n - 1))

end AlgebraicGeometry.Scheme.Modules.HasCohomologyInDegreeZero

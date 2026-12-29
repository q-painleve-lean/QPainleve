/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Derived.Basic
public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Basic

/-! # Signed cycles of complexes supported away from codimension one -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace DerivedCategory

universe w

variable {X : Scheme.{u}} [IrreducibleSpace X] [IsNoetherian X]
    [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}

/-- If the cohomology misses every codimension-one point, the signed cycle
vanishes, with no boundedness or coherence assumption. -/
theorem derivedTorsionDivisor_eq_zero_of_forall_notMem_cohomologySupport
    (hs : ∀ p : CodimensionOnePoint X, (p : X) ∉ cohomologySupport K) :
    derivedTorsionDivisor K = 0 := by
  rw [derivedTorsionDivisor_def, homologyEulerSum_def]
  apply finsum_eq_zero_of_forall_eq_zero
  intro i
  suffices h : ((homologyFunctor X.Modules i).obj K).torsionDivisorOrZero = 0 by
    rw [h, smul_zero]
  by_cases h : coherentTorsion X ((homologyFunctor X.Modules i).obj K)
  · obtain ⟨_, _, hi⟩ := coherentTorsion_iff.mp h
    rw [torsionDivisorOrZero_eq hi]
    apply WeilDivisor.ext
    intro p
    rw [WeilDivisor.coeff_zero, coeff_torsionDivisor_eq_zero_iff]
    exact fun hx ↦ hs p (mem_cohomologySupport_iff.mpr ⟨i, hx⟩)
  · exact torsionDivisorOrZero_eq_zero h

end DerivedCategory

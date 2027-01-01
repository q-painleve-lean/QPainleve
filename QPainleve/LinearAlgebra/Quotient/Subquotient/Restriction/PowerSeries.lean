/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Completion
public import QPainleve.RingTheory.PowerSeries.PolynomialCompletion
import TauCeti.RingTheory.AdicCompletion.Finite

/-! # Extending an intersection of polynomial submodules to power series -/

public section

open scoped PowerSeries Pointwise
open Polynomial AdicCompletion

namespace Submodule.Subquotient

/-- Surjectivity on first quotients splits the power series extension
of a finite projective intersection for an arbitrary family. -/
theorem isBaseChange_powerSeries_pi_inclusion
    {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R[X] M]
    (P : ι → Submodule R[X] M)
    (hz : Function.Injective fun x : M ↦ (X : R[X]) • x)
    (he : Nonempty ι ∨ Function.Surjective fun x : M ↦ (X : R[X]) • x)
    (hs : Function.Surjective (restriction P (fun i ↦ (X : R[X]) • P i)))
    [Module.Finite R[X] ↥(⨅ i, P i)] [Module.Projective R[X] ↥(⨅ i, P i)] :
    letI := fun i ↦ powerSeriesModuleAdicCompletion R ↥(P i)
    letI := fun i ↦ isScalarTower_powerSeriesModuleAdicCompletion R ↥(P i)
    IsBaseChange R⟦X⟧ (LinearMap.pi fun i ↦
      (of (Ideal.span {(X : R[X])}) ↥(P i)).comp (Submodule.inclusion (iInf_le P i))) := by
  apply isBaseChange_powerSeries_pi_of_bijective _ _
    (isBaseChange_powerSeries_of _ _ (ofTensorProduct_bijective_of_finite_projective _ _))
  convert (adicCompletionEquivPi P X hz he hs).bijective using 1
  funext x i
  exact (adicCompletionEquivPi_apply P X hz he hs x i).symm

end Submodule.Subquotient

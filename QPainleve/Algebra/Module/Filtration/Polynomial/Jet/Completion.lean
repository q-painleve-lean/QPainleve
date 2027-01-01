/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Jet.Diagonal
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.PowerSeries

/-!
# Completed positive steps

Simultaneous approximation splits the power series extension of a finite
projective polynomial lattice into the completions of the individual rows.
-/

public noncomputable section

open scoped PowerSeries Pointwise
open Polynomial Submodule AdicCompletion

namespace QPainleve

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, 0 < b i → Antitone (F i))
    (hs : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)

local notation "z" => (X : R[X])
local notation "I" => Ideal.span (singleton z : Set R[X])
local notation "Pos" => {i // 0 < b i}

variable (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x)
    [Finite {i // 0 < b i}] {d : {i // 0 < b i} → ℤ}
    (hD : Function.Surjective (filtrationDiagonal (fun i : {i // 0 < b i} ↦ F i) d))
    (c : {i // 0 < b i} → ℤ) (H : Submodule R[X] M) [Module.Finite R[X] H]
    [Module.Projective R[X] H] (hH : H = ⨅ i, positiveStep ha hs i (c i))

local notation "row(" i ")" => positiveStep ha hs i (c i)

include hz hD in
/-- The diagonal into the completed rows at a cut realizes the power
series extension of the simultaneous polynomial lattice. -/
theorem isBaseChange_positiveStepCompletion :
    letI := fun i : Pos ↦ powerSeriesModuleAdicCompletion R ↥row(i)
    letI := fun i : Pos ↦ isScalarTower_powerSeriesModuleAdicCompletion R ↥row(i)
    IsBaseChange R⟦X⟧ (LinearMap.pi fun i : Pos ↦ (of I ↥row(i)).comp
      (Submodule.inclusion (show H ≤ row(i) from hH.le.trans (iInf_le _ i)))) := by
  subst H
  exact Subquotient.isBaseChange_powerSeries_pi_inclusion _ hz.1 (.inr hz.2)
    (surjective_restriction_positiveStep_of_diagonal hz ha hs hD c)

end QPainleve

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Pure.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Recomputed intersections in towers of algebras

Cancellation of a scalar extension transports the intersection of the new
submodules, even when the original intersection does not commute with extension.
Vanishing can therefore be tested after a pure extension, including
for infinitely many submodules.
-/

public section

open TensorProduct

namespace Submodule

section

variable {ι : Sort*} {R S T M : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
  [AddCommMonoid M] [Module R M] [Algebra R S] [Algebra S T] [Algebra R T]
  [IsScalarTower R S T]

/-- Recomputing an intersection after two extensions agrees with recomputing
it after the composite. No preservation of the original intersection is needed. -/
theorem map_cancelBaseChange_iInf_baseChange (U : ι → Submodule R M) :
    (⨅ i, ((U i).baseChange S).baseChange T).map
      (AlgebraTensorModule.cancelBaseChange R S T T M).toLinearMap =
      ⨅ i, (U i).baseChange T := by
  let e := AlgebraTensorModule.cancelBaseChange R S T T M
  refine ((orderIsoMapComap e).map_iInf _).trans ?_
  exact iInf_congr fun i ↦ map_cancelBaseChange_baseChange_baseChange (U i) T

end

variable {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T] [AddCommGroup M]
    [Module R M] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]

/-- If the intersection vanishes over a pure extension of S, then
it already vanishes over S. The index set can be infinite. -/
theorem iInf_baseChange_eq_bot_of_tower {ι : Sort*}
    (hp : (Algebra.linearMap S T).IsPure)
    {U : ι → Submodule R M} (h : (⨅ i, (U i).baseChange T) = ⊥) :
    (⨅ i, (U i).baseChange S) = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have he : (⨅ i, ((U i).baseChange S).baseChange T) = ⊥ := by
    apply map_injective_of_injective
      (AlgebraTensorModule.cancelBaseChange R S T T M).injective
    rw [map_cancelBaseChange_iInf_baseChange, h, Submodule.map_bot]
  have hx' : (1 : T) ⊗ₜ[S] x ∈ ⨅ i, ((U i).baseChange S).baseChange T :=
    (mem_iInf _).mpr fun i ↦ tmul_mem_baseChange_of_mem 1 ((mem_iInf _).mp hx i)
  rw [he, mem_bot] at hx'
  exact (injective_iff_map_eq_zero _).mp (hp.mk_one (M := S ⊗[R] M)).injective _ hx'

/-- Compatibility of a finite intersection with extension to S may be
checked after any faithfully flat extension of S. -/
theorem baseChange_iInf_eq_iff_of_tower {ι : Type*} [Finite ι] [Module.FaithfullyFlat S T]
    (U : ι → Submodule R M) :
    (⨅ i, U i).baseChange S = ⨅ i, (U i).baseChange S ↔
      (⨅ i, U i).baseChange T = ⨅ i, (U i).baseChange T := by
  rw [← baseChange_inj (A := T), baseChange_iInf_of_flat T]
  have hi := map_injective_of_injective
    (AlgebraTensorModule.cancelBaseChange R S T T M).injective
  rw [← hi.eq_iff, map_cancelBaseChange_baseChange_baseChange, map_cancelBaseChange_iInf_baseChange]

end Submodule

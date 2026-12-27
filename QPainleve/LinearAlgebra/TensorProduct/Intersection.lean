/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Recomputed intersections in towers of algebras

Cancellation of a scalar extension transports the intersection of the new
submodules, even when the original intersection does not commute with extension.
Vanishing can therefore be tested after a faithfully flat extension, including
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

/-- If the intersection vanishes over a faithfully flat cover of S, then
it already vanishes over S. The index set can be infinite. -/
theorem iInf_baseChange_eq_bot_of_tower {ι : Sort*} [Module.FaithfullyFlat S T]
    {U : ι → Submodule R M} (h : (⨅ i, (U i).baseChange T) = ⊥) :
    (⨅ i, (U i).baseChange S) = ⊥ := by
  apply baseChange_injective (A := T)
  rw [baseChange_bot]
  have hi := map_injective_of_injective
    (AlgebraTensorModule.cancelBaseChange R S T T M).injective
  have he : (⨅ i, ((U i).baseChange S).baseChange T) = ⊥ := by
    apply hi
    rw [map_cancelBaseChange_iInf_baseChange, h, Submodule.map_bot]
  exact eq_bot_mono (le_iInf fun i ↦ baseChange_mono T (iInf_le _ i)) he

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

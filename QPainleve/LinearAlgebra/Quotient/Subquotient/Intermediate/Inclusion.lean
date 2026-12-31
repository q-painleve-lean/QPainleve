/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Intermediate.BaseChange
public import QPainleve.RingTheory.FittingIdeal.Inclusion

/-!
# Equations for images of intermediate submodules

Test preservation of a pair of intermediate stages on the original
subquotients. After scalar extension only the target numerator has to
stay embedded. The source stage can acquire a kernel.
-/

public section

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P Q : Submodule R M} {P' Q' : Submodule R N}
    {S : Type*} [Ring S] [Algebra R S]

namespace LinearMap

open Submodule
open Submodule.Subquotient (intermediate)

variable (f : M →ₗ[R] N) (hp : P ≤ P'.comap f) (hq : Q ≤ Q'.comap f)
    (A : Submodule R (P.Subquotient Q)) (B : Submodule R (P'.Subquotient Q'))

/-- The entries on the quotient cut out precisely those base changes
on which the map carries the first intermediate submodule into the second. -/
theorem inclusionIdeal_le_ker_iff_baseChange_intermediate
    [Module.Projective R ((P'.Subquotient Q') ⧸ B)]
    (hi : Function.Injective (P'.subtype.lTensor S)) :
    (A.map (Subquotient.map f hp hq)).inclusionIdeal B ≤ RingHom.ker (algebraMap R S) ↔
      (intermediate P Q A).baseChange S ≤
        ((intermediate P' Q' B).baseChange S).comap (f.baseChange S) := by
  rw [inclusionIdeal_le_ker_iff, Submodule.baseChange_map, Submodule.map_le_iff_le_comap,
    baseChange_intermediate_le_comap_iff f hp hq A B hi]

end LinearMap

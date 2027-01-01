/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # The quotient map induced by taking the span of transported relations -/

public section

namespace Submodule

variable {R M N : Type*} [Ring R] (S : Type*) [Ring S] [SMul R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] (f : M →ₗ[R] N) (P : Submodule R M)

/-- Map a quotient to the quotient by the span of the image over a
larger ring, without assuming that the ambient map is a base change. -/
noncomputable def toSpanQuotient : (M ⧸ P) →ₗ[R] (N ⧸ span S (f '' P)) :=
  P.liftQ (((span S (f '' P)).mkQ.restrictScalars R).comp f) fun _ hm ↦
    (Quotient.mk_eq_zero _).mpr (subset_span (Set.mem_image_of_mem f hm))

@[simp] theorem toSpanQuotient_mk (m : M) :
    toSpanQuotient S f P (Quotient.mk m) = Quotient.mk (f m) := by rfl

/-- The quotient square commutes as a square of linear maps. -/
@[simp] theorem toSpanQuotient_mkQ :
    (toSpanQuotient S f P).comp P.mkQ = ((span S (f '' P)).mkQ.restrictScalars R).comp f :=
  LinearMap.ext (toSpanQuotient_mk S f P)

end Submodule

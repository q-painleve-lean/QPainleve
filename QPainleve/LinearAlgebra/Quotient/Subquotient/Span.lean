/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Intermediate.Basic

/-! # Subquotients of scalar spans

The canonical map into the subquotient of the spans has spanning image.
-/

public section

namespace Submodule

variable {R : Type*} (S : Type*) [Ring R] [Ring S] [SMul R S]
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module S N] [IsScalarTower R S N] (f : M →ₗ[R] N) (P Q : Submodule R M)

/-- No flatness, nesting, or injectivity of the ambient map is needed for
classes of images to generate the subquotient of the two scalar spans. -/
@[simp] theorem span_range_toSpanSubquotient :
    span S (Set.range (toSpanSubquotient S f P Q)) = ⊤ := by
  rw [← Subquotient.intermediate_inj, Subquotient.intermediate_top]
  refine le_antisymm (Subquotient.intermediate_le _) (span_le.mpr ?_)
  rintro _ ⟨x, hx, rfl⟩
  let y : span S (f '' P) := ⟨f x, subset_span ⟨x, hx, rfl⟩⟩
  apply (Subquotient.coe_mem_intermediate _ y).mpr
  exact subset_span ⟨Quotient.mk (⟨x, hx⟩ : P), toSpanSubquotient_mk ..⟩

end Submodule

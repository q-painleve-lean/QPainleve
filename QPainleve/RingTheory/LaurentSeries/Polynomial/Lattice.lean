/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
public import Mathlib.RingTheory.IsTensorProduct
import QPainleve.RingTheory.Patching.Preimage
import TauCeti.RingTheory.Patching.Polynomial

/-! # Testing polynomial sections by their Laurent expansions -/

public section

open scoped LaurentPolynomial PowerSeries LaurentSeries Polynomial
open LinearMap

namespace IsBaseChange

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R[X] M]
    [AddCommGroup N] [Module R[X] N] [Module R[T;T⁻¹] N] [IsScalarTower R[X] R[T;T⁻¹] N]
    [AddCommGroup P] [Module R[T;T⁻¹] P] [Module R⸨X⸩ P] [Module R⟦X⟧ P]
    [IsScalarTower R[T;T⁻¹] R⸨X⸩ P] [IsScalarTower R⟦X⟧ R⸨X⸩ P]
    {i : M →ₗ[R[X]] N} {f : N →ₗ[R[T;T⁻¹]] P}

/-- A Laurent section comes from the polynomial module if and only if its
expansion belongs to the power series span of the polynomial sections.
The polynomial module need not be flat or finitely generated. -/
theorem mem_range_iff_mem_span_powerSeries
    (hi : IsBaseChange R[T;T⁻¹] i) (hf : IsBaseChange R⸨X⸩ f) (x : N) :
    x ∈ range i ↔ f x ∈ Submodule.span R⟦X⟧ (Set.range (f ∘ i)) := by
  have : IsScalarTower R[X] R⟦X⟧ R⸨X⸩ :=
    .of_algebraMap_eq fun p ↦ by simp; rfl
  have h := (TauCeti.glueingPair_powerSeries_X R).exactSquare R[T;T⁻¹] R⸨X⸩
  exact h.symm.mem_range_iff_mem_span hi hf x

end IsBaseChange

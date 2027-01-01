/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
public import Mathlib.RingTheory.IsTensorProduct
import TauCeti.RingTheory.LaurentSeries.Basic
import QPainleve.RingTheory.TensorProduct.Preimage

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
  let L := (range (Algebra.linearMap R⟦X⟧ R⸨X⸩)).restrictScalars R[X]
  refine hi.mem_range_iff_mem_span_of_exact hf L.mkQ ?_ ?_ ?_ x
  · intro c
    exact (Submodule.Quotient.mk_eq_zero L).mpr ⟨c, rfl⟩
  · intro p
    rw [comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact LaurentPolynomial.toLaurentSeries_mem_range_ofPowerSeries_iff
  · intro y
    obtain ⟨z, rfl⟩ := L.mkQ_surjective y
    refine ⟨LaurentSeries.trunc 0 z, Eq.symm ((Submodule.Quotient.eq L).mpr ?_)⟩
    change z - LaurentPolynomial.toLaurentSeries (LaurentSeries.trunc 0 z) ∈ L
    rw [LaurentSeries.toLaurentSeries_trunc]
    exact LaurentSeries.sub_truncLT_zero_mem_range_ofPowerSeries z

end IsBaseChange

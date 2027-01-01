/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic
import QPainleve.LinearAlgebra.TensorProduct.Kernel.Range
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Intersections of image spans along a coefficient extension

Tensoring need only preserve the inclusion of the diagonal range.
A flat diagonal cokernel suffices for every choice of coefficient algebra.
-/

public section

open Submodule LinearMap

/-- The diagonal range inclusion need only stay injective over the chosen ring. -/
theorem Submodule.baseChange_iInf_of_injective_lTensor_range_pi_mkQ
    {ι R M : Type*} [Finite ι] [CommRing R] [AddCommGroup M] [Module R M]
    (S : Type*) [Ring S] [Algebra R S] (P : ι → Submodule R M)
    (hi : Function.Injective ((range (LinearMap.pi fun i ↦ (P i).mkQ)).subtype.lTensor S)) :
    (⨅ i, P i).baseChange S = ⨅ i, (P i).baseChange S := by
  have he := congrArg ker (piQuotientBaseChange_comp S P)
  rw [ker_comp_of_ker_eq_bot _ (LinearEquiv.ker _),
    ker_baseChange_of_injective_lTensor_range S _ hi] at he
  simpa only [ker_pi, ker_mkQ] using he

namespace IsBaseChange

variable {ι R S M N : Type*} [Finite ι] [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f) (P : ι → Submodule R M)

local notation "Δ" => (LinearMap.pi fun i ↦ mkQ (P i))

include hf

/-- Test the diagonal inclusion after tensoring only with the chosen algebra. -/
theorem span_image_iInf_of_injective_lTensor_range_pi_mkQ
    (hi : Function.Injective ((range Δ).subtype.lTensor S)) :
    span S (f '' ((⨅ i, P i : Submodule R M) : Set M)) =
      ⨅ i, span S (f '' (P i : Set M)) := by
  simp only [hf.span_image_eq_map_baseChange,
    baseChange_iInf_of_injective_lTensor_range_pi_mkQ S P hi]
  exact (Submodule.orderIsoMapComap hf.equiv).map_iInf _

end IsBaseChange

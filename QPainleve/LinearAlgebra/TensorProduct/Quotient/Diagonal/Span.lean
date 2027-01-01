/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic
public import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Intersections of image spans along a coefficient extension

Tensoring need only preserve the inclusion of the diagonal range.
A flat diagonal cokernel suffices for every choice of coefficient algebra.
-/

public section

open Submodule LinearMap

namespace IsBaseChange

section

variable {ι : Sort*} {R S M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f)
    (P : ι → Submodule R M)

include hf

/-- The extension of a simultaneous bound agrees with imposing each
extended bound separately precisely when the tensor product commutes
with this intersection as an image. -/
theorem span_image_iInf_eq_iff :
    span S (f '' (⨅ i, P i : Submodule R M)) = ⨅ i, span S (f '' P i) ↔
      (⨅ i, P i).baseChange S = ⨅ i, (P i).baseChange S := by
  simp_rw [hf.span_image_eq_map_baseChange]
  exact ((orderIsoMapComap hf.equiv).map_iInf (fun i ↦ (P i).baseChange S) ▸
    (orderIsoMapComap hf.equiv).injective.eq_iff)

end

variable {ι R S M N : Type*} [Finite ι] [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f) (P : ι → Submodule R M)

local notation "Δ" => (LinearMap.pi fun i ↦ mkQ (P i))

include hf

/-- Test the diagonal inclusion after tensoring only with the chosen algebra. -/
theorem span_image_iInf_of_injective_lTensor_range_pi_mkQ
    (hi : Function.Injective ((range Δ).subtype.lTensor S)) :
    span S (f '' ((⨅ i, P i : Submodule R M) : Set M)) =
      ⨅ i, span S (f '' (P i : Set M)) :=
  (hf.span_image_iInf_eq_iff P).mpr (baseChange_iInf_of_injective_lTensor_range_pi_mkQ S P hi)

end IsBaseChange

/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Intersections of image spans along a coefficient extension

A flat diagonal cokernel suffices for extension of scalars to commute
with a finite intersection. Here the extended module can be supplied
by any base change map, including when the indexing type is empty.
-/

public section

open Submodule LinearMap

namespace IsBaseChange

variable {ι R S M N : Type*} [Finite ι] [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f) (P : ι → Submodule R M)

local notation "Δ" => (LinearMap.pi fun i ↦ mkQ (P i))

include hf

/-- Under flatness of the obstruction module, taking spans of images
preserves the intersection, even for nonflat coefficient extensions. -/
theorem span_image_iInf_of_flat_cokernel_pi_mkQ
    [Module.Flat R ((∀ i, M ⧸ P i) ⧸ range Δ)] :
    span S (f '' ((⨅ i, P i : Submodule R M) : Set M)) =
      ⨅ i, span S (f '' (P i : Set M)) := by
  simp only [hf.span_image_eq_map_baseChange, baseChange_iInf_of_flat_cokernel_pi_mkQ]
  exact (Submodule.orderIsoMapComap hf.equiv).map_iInf _

/-- Surjectivity of the diagonal at a single family of bounds suffices. -/
theorem span_image_iInf_of_surjective_pi_mkQ (hs : Function.Surjective Δ) :
    span S (f '' ((⨅ i, P i : Submodule R M) : Set M)) =
      ⨅ i, span S (f '' (P i : Set M)) := by
  have : Module.Flat R ((∀ i, M ⧸ P i) ⧸ range Δ) := by
    rw [range_eq_top.mpr hs]
    infer_instance
  exact hf.span_image_iInf_of_flat_cokernel_pi_mkQ P

end IsBaseChange

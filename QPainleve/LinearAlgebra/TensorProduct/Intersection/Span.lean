/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Span
public import QPainleve.LinearAlgebra.TensorProduct.Intersection.Basic

/-! # Simultaneous bounds in any realization of a scalar extension -/

public section

open Submodule LinearMap

namespace IsBaseChange

variable {ι R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f)
    (P : ι → Submodule R M) [Finite ι]

include hf

/-- A flat diagonal cokernel suffices for extension of a finite intersection as an image. -/
theorem span_image_iInf_of_flat_cokernel_pi_mkQ
    [Module.Flat R ((∀ i, M ⧸ P i) ⧸ range (LinearMap.pi fun i ↦ (P i).mkQ))] :
    span S (f '' (⨅ i, P i : Submodule R M)) = ⨅ i, span S (f '' P i) :=
  (hf.span_image_iInf_eq_iff P).mpr (baseChange_iInf_of_flat_cokernel_pi_mkQ S P)

/-- Independent lifts identify the span of the intersection with the intersection of spans. -/
theorem span_image_iInf_of_surjective_pi_mkQ
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ)) :
    span S (f '' (⨅ i, P i : Submodule R M)) = ⨅ i, span S (f '' P i) :=
  (hf.span_image_iInf_eq_iff P).mpr (baseChange_iInf_of_surjective_pi_mkQ S P hs)

end IsBaseChange

namespace Submodule

open Module

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Type*) [Ring S] [Algebra R S] [Finite ι] (P : ι → Submodule R M)

/-- Independent lifts preserve finite generation of the intersection. -/
theorem finite_iInf_baseChange
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ))
    [Module.Finite R (⨅ i, P i : Submodule R M)] :
    Module.Finite S ↥(⨅ i, (P i).baseChange S) :=
  finite_iInf_baseChange_of_eq S (baseChange_iInf_of_surjective_pi_mkQ S P hs)

/-- For a surjective diagonal, a flat target makes injectivity automatic. -/
theorem projective_iInf_baseChange
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ))
    [Module.Flat R (∀ i, M ⧸ P i)] [Projective R (⨅ i, P i : Submodule R M)] :
    Projective S ↥(⨅ i, (P i).baseChange S) :=
  projective_iInf_baseChange_of_eq S (baseChange_iInf_of_surjective_pi_mkQ S P hs)
    ((isPure_iInf_of_surjective_pi_mkQ hs).lTensor_injective S)

end Submodule

/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic
public import TauCeti.RingTheory.TensorProduct.IsBaseChange
import QPainleve.RingTheory.Pure.Basic

/-! # Simultaneous bounds in any realization of a scalar extension -/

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

/-- For an intersection embedded in the ambient module after tensoring,
a commuting map to a prescribed new bound exhibits scalar extension
precisely when that bound is the intersection of the extended bounds. -/
theorem restrict_iInf_iff {Q : Submodule S N}
    {g : (⨅ i, P i : Submodule R M) →ₗ[R] Q} (hg : ∀ x, (g x : N) = f x)
    (hi : Function.Injective ((⨅ i, P i).subtype.lTensor S))
    (he : (⨅ i, P i).baseChange S = ⨅ i, (P i).baseChange S) :
    IsBaseChange S g ↔ Q = ⨅ i, span S (f '' P i) := by
  rw [restrict_iff_injective_and_injOn_and_eq_span hg, and_iff_right hi,
    and_iff_right hf.liftBaseChange_injective.injOn, (hf.span_image_iInf_eq_iff P).mpr he]

end

variable {ι R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f)
    (P : ι → Submodule R M) [Finite ι]

include hf

/-- A surjective diagonal with flat target identifies the recomputed
intersection in any realization of the new ambient module with extension
of scalars of the original intersection. -/
theorem restrict_iInf_of_surjective_pi_mkQ
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ))
    [Module.Flat R (∀ i, M ⧸ P i)] {Q : ι → Submodule S N}
    (hQ : ∀ i, Q i = span S (f '' P i)) :
    IsBaseChange S (f.restrict (p := ⨅ i, P i)
      (q := (⨅ i, Q i).restrictScalars R) (by
        intro x hx
        rw [restrictScalars_mem, mem_iInf]
        intro i
        rw [hQ]
        exact subset_span ⟨x, (mem_iInf _).mp hx i, rfl⟩)) := by
  apply (hf.restrict_iInf_iff P (Q := ⨅ i, Q i) (fun _ ↦ rfl)
    ((isPure_iInf_of_surjective_pi_mkQ hs).lTensor_injective S)
    (baseChange_iInf_of_surjective_pi_mkQ S P hs)).mpr
  exact iInf_congr hQ

end IsBaseChange

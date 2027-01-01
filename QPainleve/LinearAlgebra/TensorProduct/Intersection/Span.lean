/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic
public import TauCeti.RingTheory.TensorProduct.IsBaseChange
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Basic

/-! # Simultaneous bounds in any realization of a scalar extension -/

public section

open Submodule LinearMap

/-- If taking spans preserves the intersection of the pairwise bounds,
rowwise compatibility implies compatibility of the simultaneous bounds. -/
theorem Submodule.span_image_iInf_inf_of_span_image_iInf {ι : Sort*} {R S M N : Type*}
    [Semiring R] [Semiring S] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
    [Module S N] {f : M → N} (U V : ι → Submodule R M)
    (hd : span S (f '' (⨅ i, U i ⊓ V i : Submodule R M)) =
      ⨅ i, span S (f '' (U i ⊓ V i : Submodule R M)))
    (he : ∀ i, span S (f '' U i) ⊓ span S (f '' V i) =
      span S (f '' (U i ⊓ V i : Submodule R M))) :
    span S (f '' (⨅ i, U i : Submodule R M)) ⊓ span S (f '' (⨅ i, V i : Submodule R M)) =
      span S (f '' (⨅ i, U i ⊓ V i : Submodule R M)) := by
  refine le_antisymm ?_ (le_inf (span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr
    (iInf_mono fun _ ↦ inf_le_left)))) (span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr
      (iInf_mono fun _ ↦ inf_le_right)))))
  rw [hd]
  refine le_iInf fun i ↦ ?_
  rw [← he i]
  exact inf_le_inf (span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr (iInf_le U i))))
    (span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr (iInf_le V i))))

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

variable {ι R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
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

/-- The span of the intersection of two simultaneous bounds can be
computed row by row when the joint diagonal is surjective. -/
theorem span_image_iInf_inf_of_surjective_pi_mkQ
    (U V : ι → Submodule R M)
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (U i ⊓ V i).mkQ))
    (he : ∀ i, span S (f '' U i) ⊓ span S (f '' V i) =
      span S (f '' (U i ⊓ V i : Submodule R M))) :
    span S (f '' (⨅ i, U i : Submodule R M)) ⊓ span S (f '' (⨅ i, V i : Submodule R M)) =
      span S (f '' (⨅ i, U i ⊓ V i : Submodule R M)) := by
  exact span_image_iInf_inf_of_span_image_iInf U V
    (hf.span_image_iInf_of_surjective_pi_mkQ _ hs) he

/-- With flat diagonal cokernel, injectivity on the intersection suffices for the
restricted map to realize scalar extension. -/
theorem restrict_iInf_of_flat_cokernel_pi_mkQ_of_injective
    [Module.Flat R ((∀ i, M ⧸ P i) ⧸ range (LinearMap.pi fun i ↦ (P i).mkQ))]
    (hi : Function.Injective ((⨅ i, P i).subtype.lTensor S))
    {Q : ι → Submodule S N}
    (hQ : ∀ i, Q i = span S (f '' P i)) :
    IsBaseChange S (f.restrict (p := ⨅ i, P i)
      (q := (⨅ i, Q i).restrictScalars R) (by
        intro x hx
        rw [restrictScalars_mem, mem_iInf]
        intro i
        rw [hQ]
        exact subset_span ⟨x, (mem_iInf _).mp hx i, rfl⟩)) := by
  exact (restrict_iff_injective_and_injOn_and_eq_span (f := f) (fun _ ↦ rfl)).mpr
    ⟨hi, hf.liftBaseChange_injective.injOn, (iInf_congr hQ).trans
      (hf.span_image_iInf_of_flat_cokernel_pi_mkQ P).symm⟩

/-- For independent lifts, injectivity on the intersection suffices for the
restricted map to realize scalar extension. -/
theorem restrict_iInf_of_surjective_pi_mkQ_of_injective
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ))
    (hi : Function.Injective ((⨅ i, P i).subtype.lTensor S))
    {Q : ι → Submodule S N}
    (hQ : ∀ i, Q i = span S (f '' P i)) :
    IsBaseChange S (f.restrict (p := ⨅ i, P i)
      (q := (⨅ i, Q i).restrictScalars R) (by
        intro x hx
        rw [restrictScalars_mem, mem_iInf]
        intro i
        rw [hQ]
        exact subset_span ⟨x, (mem_iInf _).mp hx i, rfl⟩)) := by
  have : Module.Flat R ((∀ i, M ⧸ P i) ⧸ range (LinearMap.pi fun i ↦ (P i).mkQ)) := by
    rw [range_eq_top.mpr hs]
    infer_instance
  exact hf.restrict_iInf_of_flat_cokernel_pi_mkQ_of_injective P hi hQ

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
  exact hf.restrict_iInf_of_surjective_pi_mkQ_of_injective P hs
    ((isPure_iInf_of_surjective_pi_mkQ hs).lTensor_injective S) hQ

end IsBaseChange

namespace Submodule

open Module

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Type*) [Ring S] [Algebra R S] [Finite ι] (P : ι → Submodule R M)

attribute [local instance] Submodule.extendedGroup

/-- Independent lifts and a finite projective intersection persist after
extension to any algebra preserving injectivity of the intersection. -/
theorem finite_projective_iInf_baseChange_of_injective
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ))
    (hi : Function.Injective ((⨅ i, P i).subtype.lTensor S))
    [Module.Finite R (⨅ i, P i : Submodule R M)] [Projective R (⨅ i, P i : Submodule R M)] :
    Function.Surjective (LinearMap.pi fun i ↦ ((P i).baseChange S).mkQ) ∧
      Module.Finite S ↥(⨅ i, (P i).baseChange S) ∧ Projective S ↥(⨅ i, (P i).baseChange S) := by
  let e := iInfEquivOfEq S (baseChange_iInf_of_surjective_pi_mkQ S P hs) hi
  exact ⟨surjective_pi_mkQ_baseChange S P hs, Module.Finite.equiv e, Projective.of_equiv e⟩

/-- Flat principal parts make injectivity automatic for every coefficient algebra. -/
theorem finite_projective_iInf_baseChange
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ))
    [Module.Flat R (∀ i, M ⧸ P i)]
    [Module.Finite R (⨅ i, P i : Submodule R M)] [Projective R (⨅ i, P i : Submodule R M)] :
    Function.Surjective (LinearMap.pi fun i ↦ ((P i).baseChange S).mkQ) ∧
      Module.Finite S ↥(⨅ i, (P i).baseChange S) ∧ Projective S ↥(⨅ i, (P i).baseChange S) :=
  finite_projective_iInf_baseChange_of_injective S P hs
    ((isPure_iInf_of_surjective_pi_mkQ hs).lTensor_injective S)

end Submodule

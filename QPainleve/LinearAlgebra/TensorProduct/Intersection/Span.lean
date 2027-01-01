/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Sequence
public import TauCeti.RingTheory.TensorProduct.IsBaseChange
public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Span
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Basic

/-! # Simultaneous bounds in any realization of a scalar extension -/

public section

open Submodule LinearMap

/-- If taking spans preserves the intersection of the pairwise bounds,
compatibility on incomparable rows suffices for the simultaneous bounds. -/
theorem Submodule.span_image_iInf_inf_of_span_image_iInf {ι : Sort*} {R S M N : Type*}
    [Semiring R] [Semiring S] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
    [Module S N] {f : M → N} (U V : ι → Submodule R M)
    (hd : span S (f '' (⨅ i, U i ⊓ V i : Submodule R M)) =
      ⨅ i, span S (f '' (U i ⊓ V i : Submodule R M)))
    (he : ∀ i, ¬ U i ≤ V i → ¬ V i ≤ U i → span S (f '' U i) ⊓ span S (f '' V i) =
      span S (f '' (U i ⊓ V i : Submodule R M))) :
    span S (f '' (⨅ i, U i : Submodule R M)) ⊓ span S (f '' (⨅ i, V i : Submodule R M)) =
      span S (f '' (⨅ i, U i ⊓ V i : Submodule R M)) := by
  refine le_antisymm ?_ (le_inf (span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr
    (iInf_mono fun _ ↦ inf_le_left)))) (span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr
      (iInf_mono fun _ ↦ inf_le_right)))))
  rw [hd]
  refine le_iInf fun i ↦ ?_
  by_cases h : U i ≤ V i
  · rw [inf_eq_left.mpr h]
    exact inf_le_left.trans (span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr (iInf_le U i))))
  by_cases k : V i ≤ U i
  · rw [inf_eq_right.mpr k]
    exact inf_le_right.trans (span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr (iInf_le V i))))
  rw [← he i h k]
  exact inf_le_inf (span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr (iInf_le U i))))
    (span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr (iInf_le V i))))

namespace IsBaseChange

section

variable {ι : Sort*} {R S M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f)
    (P : ι → Submodule R M)

include hf

/-- Restriction to an image span gives base change if tensoring preserves the inclusion. -/
theorem restrict_of_injective_of_eq_span {U : Submodule R M} {V : Submodule S N}
    {g : U →ₗ[R] V} (hg : ∀ x, (g x : N) = f x)
    (hi : Function.Injective (U.subtype.lTensor S)) (he : V = span S (f '' U)) :
    IsBaseChange S g :=
  (restrict_iff_injective_and_injOn_and_eq_span hg).mpr
    ⟨hi, hf.liftBaseChange_injective.injOn, he⟩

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
    [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f)
    (P : ι → Submodule R M) [Finite ι]

include hf

/-- A flat diagonal cokernel suffices for extension of a finite intersection as an image. -/
theorem span_image_iInf_of_flat_cokernel_pi_mkQ
    [Module.Flat R ((∀ i, M ⧸ P i) ⧸ range (LinearMap.pi fun i ↦ (P i).mkQ))] :
    span S (f '' (⨅ i, P i : Submodule R M)) = ⨅ i, span S (f '' P i) :=
  hf.span_image_iInf_of_injective_lTensor_range_pi_mkQ P
    ((isPure_subtype_restrictScalars_of_flat_quotient (R := R)
      (range (LinearMap.pi fun i ↦ (P i).mkQ))).lTensor_injective S)

/-- Independent lifts identify the span of the intersection with the intersection of spans. -/
theorem span_image_iInf_of_surjective_pi_mkQ
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ)) :
    span S (f '' (⨅ i, P i : Submodule R M)) = ⨅ i, span S (f '' P i) :=
  (hf.span_image_iInf_eq_iff P).mpr (baseChange_iInf_of_surjective_pi_mkQ S P hs)

/-- With the diagonal image still embedded, injectivity on the intersection suffices for the
restricted map to realize scalar extension. -/
theorem restrict_iInf_of_injective
    (hr : Function.Injective ((range (LinearMap.pi fun i ↦ (P i).mkQ)).subtype.lTensor S))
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
  exact hf.restrict_of_injective_of_eq_span (fun _ ↦ rfl) hi
    ((iInf_congr hQ).trans (hf.span_image_iInf_of_injective_lTensor_range_pi_mkQ P hr).symm)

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
  exact hf.restrict_iInf_of_injective P
    ((isPure_subtype_restrictScalars_of_flat_quotient (R := R)
      (range (LinearMap.pi fun i ↦ (P i).mkQ))).lTensor_injective S) hi hQ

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

section

variable {ι : Sort*} {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (S : Type*) [Semiring S] [Algebra R S] {P : ι → Submodule R M}
    (he : (⨅ i, P i).baseChange S = ⨅ i, (P i).baseChange S)

include he

/-- Finite generation passes to the intersection as an image, even if tensoring
does not preserve its inclusion. -/
theorem finite_iInf_baseChange_of_eq [Module.Finite R (⨅ i, P i : Submodule R M)] :
    Module.Finite S ↥(⨅ i, (P i).baseChange S) := by
  rw [← he]
  exact Module.Finite.range ((⨅ i, P i).subtype.baseChange S)

/-- Projectivity passes to the intersection if its inclusion stays injective. -/
theorem projective_iInf_baseChange_of_eq
    (hi : Function.Injective ((⨅ i, P i).subtype.lTensor S))
    [Projective R (⨅ i, P i : Submodule R M)] :
    Projective S ↥(⨅ i, (P i).baseChange S) :=
  Projective.of_equiv (iInfEquivOfEq S he hi)

end

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Type*) [Ring S] [Algebra R S] [Finite ι] (P : ι → Submodule R M)

/-- A single extension preserving the diagonal image preserves finite generation. -/
theorem finite_iInf_baseChange_of_injective
    (hr : Function.Injective ((range (LinearMap.pi fun i ↦ (P i).mkQ)).subtype.lTensor S))
    [Module.Finite R (⨅ i, P i : Submodule R M)] :
    Module.Finite S ↥(⨅ i, (P i).baseChange S) :=
  finite_iInf_baseChange_of_eq S (baseChange_iInf_of_injective_lTensor_range_pi_mkQ S P hr)

/-- Preserving both the diagonal image and the intersection preserves projectivity. -/
theorem projective_iInf_baseChange_of_injective
    (hr : Function.Injective ((range (LinearMap.pi fun i ↦ (P i).mkQ)).subtype.lTensor S))
    (hi : Function.Injective ((⨅ i, P i).subtype.lTensor S))
    [Projective R (⨅ i, P i : Submodule R M)] :
    Projective S ↥(⨅ i, (P i).baseChange S) :=
  projective_iInf_baseChange_of_eq S (baseChange_iInf_of_injective_lTensor_range_pi_mkQ S P hr) hi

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

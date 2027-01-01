/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.TensorProduct.Quotient
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Span
import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Basic
import QPainleve.RingTheory.Pure.Basic

/-! # Subquotients of image spans under scalar extension

For non-nested endpoints the relevant relation module is their
intersection. The new numerator can be given independently, with
no ambient base change assumption.
-/

public section

open Submodule LinearMap

namespace IsBaseChange

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N} {P Q : Submodule R M} {U V : Submodule S N}

/-- If the numerator extends, the subquotient extends exactly when
the new relations in the numerator come from the old intersection. -/
theorem subquotient_iff_inf_eq_span_image {u : P →ₗ[R] U} (hu : IsBaseChange S u)
    (h : ∀ x, (u x : N) = f x)
    {g : P.Subquotient Q →ₗ[R] U.Subquotient V}
    (hg : ∀ x : P, g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (u x)) :
    IsBaseChange S g ↔ U ⊓ V = span S (f '' (P ⊓ Q : Submodule R M)) := by
  rw [hu.quotient_iff_ker_eq_span_image (mkQ_surjective (Q.comap P.subtype))
    (mkQ_surjective (V.comap U.subtype)) hg, ker_mkQ, ker_mkQ,
    ← (map_injective_of_injective U.subtype_injective).eq_iff,
    map_comap_subtype, Submodule.map_span, Set.image_image,
    ← map_comap_subtype P Q, Submodule.map_coe, Set.image_image]
  simp only [subtype_apply, h]

/-- For an embedded numerator, the natural map to the subquotient
of spans realizes scalar extension exactly when the two spans have
the predicted intersection. The denominator need not stay embedded. -/
theorem toSpanSubquotient_iff (hf : IsBaseChange S f) (P Q : Submodule R M)
    (hi : Function.Injective (P.subtype.lTensor S)) :
    IsBaseChange S (toSpanSubquotient S f P Q) ↔
      span S (f '' P) ⊓ span S (f '' Q) = span S (f '' (P ⊓ Q : Submodule R M)) := by
  let u : P →ₗ[R] span S (f '' P) :=
    f.restrict (q := (span S (f '' P)).restrictScalars R)
      (fun x hx ↦ subset_span ⟨x, hx, rfl⟩)
  have hu : IsBaseChange S u :=
    (restrict_iff_injective_and_injOn_and_eq_span (f := f) (Q := span S (f '' P))
      (g := u) (fun _ ↦ rfl)).mpr ⟨hi, hf.liftBaseChange_injective.injOn, rfl⟩
  exact hu.subquotient_iff_inf_eq_span_image (f := f) (fun _ ↦ rfl)
    (toSpanSubquotient_mk S f P Q)

/-- For two finite families, simultaneous lifting modulo the pairwise
intersections reduces scalar extension of the interval to extension of
each pairwise intersection. The latter is automatic for comparable pairs. -/
theorem toSpanSubquotient_iInf_of_injective {ι : Type*} [Finite ι] (hf : IsBaseChange S f)
    (U V : ι → Submodule R M)
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (U i ⊓ V i).mkQ))
    (hi : Function.Injective ((⨅ i, U i).subtype.lTensor S))
    (he : ∀ i, span S (f '' U i) ⊓ span S (f '' V i) =
      span S (f '' (U i ⊓ V i : Submodule R M))) :
    IsBaseChange S (toSpanSubquotient S f (⨅ i, U i) (⨅ i, V i)) := by
  let D i := U i ⊓ V i
  have hu := Subquotient.surjective_pi_mkQ_of_le U D (fun _ ↦ inf_le_left) hs
  have hv := Subquotient.surjective_pi_mkQ_of_le V D (fun _ ↦ inf_le_right) hs
  rw [hf.toSpanSubquotient_iff _ _ hi, ← iInf_inf_eq,
    hf.span_image_iInf_of_surjective_pi_mkQ U hu,
    hf.span_image_iInf_of_surjective_pi_mkQ V hv,
    hf.span_image_iInf_of_surjective_pi_mkQ D hs, ← iInf_inf_eq]
  exact iInf_congr he

/-- Flat principal parts for the numerator suffice for every coefficient algebra. -/
theorem toSpanSubquotient_iInf {ι : Type*} [Finite ι] (hf : IsBaseChange S f)
    (U V : ι → Submodule R M)
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (U i ⊓ V i).mkQ))
    [Module.Flat R (∀ i, M ⧸ U i)]
    (he : ∀ i, span S (f '' U i) ⊓ span S (f '' V i) =
      span S (f '' (U i ⊓ V i : Submodule R M))) :
    IsBaseChange S (toSpanSubquotient S f (⨅ i, U i) (⨅ i, V i)) := by
  have hu := Subquotient.surjective_pi_mkQ_of_le U (fun i ↦ U i ⊓ V i)
    (fun _ ↦ inf_le_left) hs
  exact hf.toSpanSubquotient_iInf_of_injective U V hs
    ((isPure_iInf_of_surjective_pi_mkQ hu).lTensor_injective S) he

end IsBaseChange

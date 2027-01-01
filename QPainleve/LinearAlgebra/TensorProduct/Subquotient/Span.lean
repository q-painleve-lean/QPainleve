/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.TensorProduct.Quotient
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Basic
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Span
import QPainleve.LinearAlgebra.Quotient.Subquotient.Span
import QPainleve.RingTheory.Pure.Basic
import QPainleve.RingTheory.TensorProduct.IsBaseChange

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
    {g : P.Subquotient Q →ₗ[R] U.Subquotient V}
    (hg : ∀ x : P, g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (u x)) :
    IsBaseChange S g ↔ U ⊓ V = (span S (u '' (Q.comap P.subtype : Set P))).map U.subtype := by
  rw [hu.quotient_iff_ker_eq_span_image (mkQ_surjective (Q.comap P.subtype))
    (mkQ_surjective (V.comap U.subtype)) hg, ker_mkQ, ker_mkQ,
    ← (map_injective_of_injective U.subtype_injective).eq_iff, map_comap_subtype]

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
  rw [hu.subquotient_iff_inf_eq_span_image (toSpanSubquotient_mk S f P Q),
    Submodule.map_span, Set.image_image, ← map_comap_subtype P Q, Submodule.map_coe,
    Set.image_image]
  rfl

/-- Compatibility of the intersection of the row denominators suffices,
even for an infinite family with no independent lifting hypothesis. -/
theorem toSpanSubquotient_iInf_of_span_image_iInf {ι : Sort*}
    (hf : IsBaseChange S f)
    (U V : ι → Submodule R M)
    (hd : span S (f '' (⨅ i, U i ⊓ V i : Submodule R M)) =
      ⨅ i, span S (f '' (U i ⊓ V i : Submodule R M)))
    (hi : Function.Injective ((⨅ i, U i).subtype.lTensor S))
    (he : ∀ i, ¬ U i ≤ V i → span S (f '' U i) ⊓ span S (f '' V i) =
      span S (f '' (U i ⊓ V i : Submodule R M))) :
    IsBaseChange S (toSpanSubquotient S f (⨅ i, U i) (⨅ i, V i)) := by
  rw [hf.toSpanSubquotient_iff _ _ hi, ← iInf_inf_eq]
  exact span_image_iInf_inf_of_span_image_iInf U V hd he

/-- For two finite families, flatness of the diagonal cokernel for the
pairwise intersections suffices when each intersection extends correctly. -/
theorem toSpanSubquotient_iInf_of_injective {ι : Type*} [Finite ι] (hf : IsBaseChange S f)
    (U V : ι → Submodule R M)
    [Module.Flat R ((∀ i, M ⧸ (U i ⊓ V i : Submodule R M)) ⧸
      range (LinearMap.pi fun i ↦ (U i ⊓ V i).mkQ))]
    (hi : Function.Injective ((⨅ i, U i).subtype.lTensor S))
    (he : ∀ i, ¬ U i ≤ V i → span S (f '' U i) ⊓ span S (f '' V i) =
      span S (f '' (U i ⊓ V i : Submodule R M))) :
    IsBaseChange S (toSpanSubquotient S f (⨅ i, U i) (⨅ i, V i)) := by
  exact hf.toSpanSubquotient_iInf_of_span_image_iInf U V
    (hf.span_image_iInf_of_flat_cokernel_pi_mkQ _) hi he

/-- Independent lifts in the source identify the simultaneous subquotient
with the product of the rows. It suffices that each nonzero row extends.
No base change hypothesis on the ambient map or the intersections is needed. -/
theorem _root_.Submodule.Subquotient.IndependentLifts.isBaseChange_toSpanSubquotient_iInf
    {ι : Type*} [Finite ι] {U V : ι → Submodule R M} (hl : Subquotient.IndependentLifts U V)
    (hrow : ∀ i, ¬ U i ≤ V i → IsBaseChange S (toSpanSubquotient S f (U i) (V i))) :
    IsBaseChange S (toSpanSubquotient S f (⨅ i, U i) (⨅ i, V i)) := by
  let A (P : Submodule R M) := span S (f '' P)
  have hle (P : ι → Submodule R M) (i : ι) : A (⨅ j, P j) ≤ (A (P i)).comap LinearMap.id :=
    span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr (iInf_le P i)))
  let g := LinearMap.pi fun i ↦ Subquotient.map LinearMap.id (hle U i) (hle V i)
  have hall (i : ι) : IsBaseChange S (toSpanSubquotient S f (U i) (V i)) := by
    by_cases h : U i ≤ V i
    · have : Subsingleton ((U i).Subquotient (V i)) := Subquotient.subsingleton_iff.mpr h
      have : Subsingleton ((span S (f '' U i)).Subquotient (span S (f '' V i))) :=
        Subquotient.subsingleton_iff.mpr (span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr h)))
      exact IsBaseChange.of_equiv (LinearEquiv.ofSubsingleton _ _) fun _ ↦ Subsingleton.elim _ _
    exact hrow i h
  have h := (IsBaseChange.pi _ hall).comp_equiv (Subquotient.simultaneousEquiv U V hl) _
  refine ((comp_iff_of_span_range_eq_top (g := g) (span_range_toSpanSubquotient ..)).mp ?_).1
  convert h using 1
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  funext i
  simp only [g, A, comp_apply, restrictScalars_apply, pi_apply, toSpanSubquotient_mk,
    LinearEquiv.coe_toLinearMap, Subquotient.simultaneousEquiv_apply,
    proj_apply, Subquotient.simultaneous_mk, Subquotient.map_mk]
  rfl

/-- It also suffices to preserve injectivity on the individual numerators
with nonzero row intervals. The simultaneous numerator need not remain embedded. -/
theorem toSpanSubquotient_iInf_of_injective_rows {ι : Type*} [Finite ι] (hf : IsBaseChange S f)
    (U V : ι → Submodule R M)
    (hl : Subquotient.IndependentLifts U V)
    (hi : ∀ i, ¬ U i ≤ V i → Function.Injective ((U i).subtype.lTensor S))
    (he : ∀ i, ¬ U i ≤ V i → span S (f '' U i) ⊓ span S (f '' V i) =
      span S (f '' (U i ⊓ V i : Submodule R M))) :
    IsBaseChange S (toSpanSubquotient S f (⨅ i, U i) (⨅ i, V i)) := by
  apply hl.isBaseChange_toSpanSubquotient_iInf
  intro i h
  exact (hf.toSpanSubquotient_iff _ _ (hi i h)).mpr (he i h)

/-- Flat principal parts on the rows with nonzero intervals suffice for
every coefficient algebra. -/
theorem toSpanSubquotient_iInf {ι : Type*} [Finite ι] (hf : IsBaseChange S f)
    (U V : ι → Submodule R M)
    (hl : Subquotient.IndependentLifts U V)
    (hflat : ∀ i, ¬ U i ≤ V i → Module.Flat R (M ⧸ U i))
    (he : ∀ i, ¬ U i ≤ V i → span S (f '' U i) ⊓ span S (f '' V i) =
      span S (f '' (U i ⊓ V i : Submodule R M))) :
    IsBaseChange S (toSpanSubquotient S f (⨅ i, U i) (⨅ i, V i)) := by
  refine hf.toSpanSubquotient_iInf_of_injective_rows U V hl ?_ he
  intro i hi
  have := hflat i hi
  exact (isPure_subtype_restrictScalars_of_flat_quotient (R := R) (U i)).lTensor_injective S

end IsBaseChange

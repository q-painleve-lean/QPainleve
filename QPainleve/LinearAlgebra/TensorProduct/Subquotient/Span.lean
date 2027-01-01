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
import QPainleve.LinearAlgebra.Quotient.Subquotient.Simultaneous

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

/-- Compatibility of the intersection of the row denominators suffices,
even for an infinite family with no independent lifting hypothesis. -/
theorem toSpanSubquotient_iInf_of_span_image_iInf {ι : Sort*}
    (hf : IsBaseChange S f)
    (U V : ι → Submodule R M)
    (hd : span S (f '' (⨅ i, U i ⊓ V i : Submodule R M)) =
      ⨅ i, span S (f '' (U i ⊓ V i : Submodule R M)))
    (hi : Function.Injective ((⨅ i, U i).subtype.lTensor S))
    (he : ∀ i, span S (f '' U i) ⊓ span S (f '' V i) =
      span S (f '' (U i ⊓ V i : Submodule R M))) :
    IsBaseChange S (toSpanSubquotient S f (⨅ i, U i) (⨅ i, V i)) := by
  rw [hf.toSpanSubquotient_iff _ _ hi, ← iInf_inf_eq]
  exact span_image_iInf_inf_of_span_image_iInf U V hd he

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
  exact hf.toSpanSubquotient_iInf_of_span_image_iInf U V
    (hf.span_image_iInf_of_surjective_pi_mkQ _ hs) hi he

open TensorProduct in
/-- It also suffices to preserve injectivity on the individual numerators
with nonzero row intervals. The simultaneous numerator need not remain embedded. -/
theorem toSpanSubquotient_iInf_of_injective_rows {ι : Type*} [Finite ι] (hf : IsBaseChange S f)
    (U V : ι → Submodule R M)
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (U i ⊓ V i).mkQ))
    (hi : ∀ i, ¬ U i ≤ V i → Function.Injective ((U i).subtype.lTensor S))
    (he : ∀ i, span S (f '' U i) ⊓ span S (f '' V i) =
      span S (f '' (U i ⊓ V i : Submodule R M))) :
    IsBaseChange S (toSpanSubquotient S f (⨅ i, U i) (⨅ i, V i)) := by
  let D i := U i ⊓ V i
  have hd : D ≤ U := fun _ ↦ inf_le_left
  have hl := Subquotient.independentLifts_of_surjective_pi_mkQ U D hd hs
  have hD := baseChange_iInf_of_surjective_pi_mkQ S D hs
  have hU := hl.baseChange_iInf (iInf_mono hd) hD
  have hrow (i : ι) (h : D i < U i) := hi i fun hle ↦ h.not_ge (le_inf le_rfl hle)
  have heq := (span_image_iInf_inf_of_span_image_iInf U V
    ((hf.span_image_iInf_eq_iff D).mpr hD) he).symm
  let e := hl.recomputedEquiv S hd hrow hD
  let t := Subquotient.congr hf.equiv
    (hU ▸ (hf.span_image_eq_map_baseChange (⨅ i, U i)).symm :
      (⨅ i, (U i).baseChange S).map hf.equiv.toLinearMap = _)
    (hD ▸ (hf.span_image_eq_map_baseChange (⨅ i, D i)).symm :
      (⨅ i, (D i).baseChange S).map hf.equiv.toLinearMap = _)
  let a : (⨅ i, U i).Subquotient (⨅ i, V i) ≃ₗ[R] (⨅ i, U i).Subquotient (⨅ i, D i) :=
    quotEquivOfEq _ _ (by simp only [D, iInf_inf_eq, comap_inf, comap_subtype_self, top_inf_eq])
  let b : (span S (f '' (⨅ i, U i : Submodule R M))).Subquotient
      (span S (f '' (⨅ i, D i : Submodule R M))) ≃ₗ[S]
      (span S (f '' (⨅ i, U i : Submodule R M))).Subquotient
        (span S (f '' (⨅ i, V i : Submodule R M))) :=
    quotEquivOfEq _ _ (by rw [heq, comap_inf, comap_subtype_self, top_inf_eq])
  refine IsBaseChange.of_equiv
    ((LinearEquiv.baseChange R S _ _ a).trans (e.symm.trans (t.trans b))) ?_
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hx := hl.recomputedEquiv_mk_tmul S hd hrow hD 1 x
  rw [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, show a (Submodule.Quotient.mk x) =
    Submodule.Quotient.mk x from rfl, LinearEquiv.trans_apply,
    show e.symm _ = _ from e.symm_apply_eq.mpr hx.symm, LinearEquiv.trans_apply,
    toSpanSubquotient_mk]
  simp only [t, b, Subquotient.congr_mk, quotEquivOfEq_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp [hf.equiv_tmul]))

/-- Flat principal parts on the rows with nonzero intervals suffice for
every coefficient algebra. -/
theorem toSpanSubquotient_iInf {ι : Type*} [Finite ι] (hf : IsBaseChange S f)
    (U V : ι → Submodule R M)
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (U i ⊓ V i).mkQ))
    (hflat : ∀ i, ¬ U i ≤ V i → Module.Flat R (M ⧸ U i))
    (he : ∀ i, span S (f '' U i) ⊓ span S (f '' V i) =
      span S (f '' (U i ⊓ V i : Submodule R M))) :
    IsBaseChange S (toSpanSubquotient S f (⨅ i, U i) (⨅ i, V i)) := by
  refine hf.toSpanSubquotient_iInf_of_injective_rows U V hs ?_ he
  intro i hi
  have := hflat i hi
  exact (isPure_subtype_restrictScalars_of_flat_quotient (R := R) (U i)).lTensor_injective S

end IsBaseChange

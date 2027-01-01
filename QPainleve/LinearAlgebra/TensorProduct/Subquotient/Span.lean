/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.TensorProduct.Quotient
public import TauCeti.LinearAlgebra.Quotient.Subquotient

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

end IsBaseChange

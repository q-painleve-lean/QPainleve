/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Intermediate.Basic
public import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Basic
import QPainleve.LinearAlgebra.Quotient.Subquotient.Intermediate.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Bilinear images of intermediate submodules after scalar extension

A family preserving the numerators and their intersections with the
denominators induces a bilinear map on the subquotients.
After any scalar extension, the image of a stage on the
subquotient computes the ambient image modulo the target denominator.
The submodule of parameters may be specified over the new base.
-/

public noncomputable section

open scoped TensorProduct
open Submodule Submodule.Subquotient

namespace LinearMap

variable {R S M V W : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {P Q : Submodule R V} {P' Q' : Submodule R W}
    (b : M →ₗ[R] V →ₗ[R] W) (hp : ∀ x, P ≤ P'.comap (b x))
    (hq : ∀ x, P ⊓ Q ≤ Q'.comap (b x))

variable (L : Submodule S (S ⊗[R] M)) (A : Submodule R (P.Subquotient Q))
    (B : Submodule R (P'.Subquotient Q'))

/-- Pulling the subquotient image back along the extended quotient map,
then mapping into the extended ambient module, adds precisely the extended
intersection of the two target bounds to the ambient image. -/
theorem map_comap_map₂_subquotient₂_baseChange :
    ((map₂ ((b.subquotient₂ hp hq).baseChange₂ S) L (A.baseChange S)).comap
      ((Q'.comap P'.subtype).mkQ.baseChange S)).map (P'.subtype.baseChange S) =
      map₂ (b.baseChange₂ S) L ((intermediate P Q A).baseChange S) ⊔
        (P' ⊓ Q').baseChange S := by
  obtain ⟨a, ha, he⟩ := b.exists_lift_subquotient₂ hp hq
  have hm := map_map₂_baseChange₂_of_comm _ a _ _ he L (A.comap (Q.comap P.subtype).mkQ)
  rw [map_comap_eq_of_surjective (Submodule.mkQ_surjective _)] at hm
  rw [← hm, comap_map_eq, Submodule.map_sup, map_map₂_baseChange₂_of_comm _ a _ _ ha,
    ker_baseChange_of_surjective _ _ (Submodule.mkQ_surjective _), ker_mkQ, ← baseChange_map,
    map_comap_subtype, intermediate_def]

/-- Equality on the extended subquotient implies equality of the lifted
stages modulo the target denominator. No embedding hypothesis is needed. -/
theorem map₂_baseChange₂_intermediate_sup_eq
    (h : map₂ ((b.subquotient₂ hp hq).baseChange₂ S) L (A.baseChange S) = B.baseChange S) :
    map₂ (b.baseChange₂ S) L ((intermediate P Q A).baseChange S) ⊔
      (P' ⊓ Q').baseChange S = (intermediate P' Q' B).baseChange S := by
  rw [← map_comap_map₂_subquotient₂_baseChange b hp hq, h, baseChange_intermediate_eq_map B]

/-- The ambient test detects equality on the extended subquotient if the
kernel of the extended inclusion vanishes in the target subquotient. -/
theorem map₂_subquotient₂_baseChange_eq_iff
    (hi : ker (P'.subtype.baseChange S) ≤ ker ((Q'.comap P'.subtype).mkQ.baseChange S)) :
    map₂ ((b.subquotient₂ hp hq).baseChange₂ S) L (A.baseChange S) = B.baseChange S ↔
      map₂ (b.baseChange₂ S) L ((intermediate P Q A).baseChange S) ⊔
        (P' ⊓ Q').baseChange S = (intermediate P' Q' B).baseChange S := by
  refine ⟨b.map₂_baseChange₂_intermediate_sup_eq hp hq L A B, fun h ↦ ?_⟩
  rw [← map_comap_map₂_subquotient₂_baseChange b hp hq,
    baseChange_intermediate_eq_map B] at h
  have he := congrArg (comap (P'.subtype.baseChange S)) h
  rw [comap_map_eq_self (hi.trans (ker_le_comap _)),
    comap_map_eq_self (hi.trans (ker_le_comap _)),
    (comap_injective_of_surjective
      (baseChange_surjective _ (Submodule.mkQ_surjective _))).eq_iff] at he
  exact he

/-- Vanishing of the induced map on the extended subquotients detects
inclusion in the extended target denominator. It suffices that the
kernel of the target inclusion die in the extended subquotient. -/
theorem subquotient₂_baseChange₂_apply_eq_zero_iff
    (hi : ker (P'.subtype.baseChange S) ≤ ker ((Q'.comap P'.subtype).mkQ.baseChange S))
    (x : S ⊗[R] M) :
    (b.subquotient₂ hp hq).baseChange₂ S x = 0 ↔
      (P.baseChange S).map (b.baseChange₂ S x) ≤ (P' ⊓ Q').baseChange S := by
  have he := b.map₂_subquotient₂_baseChange_eq_iff hp hq (span S {x}) ⊤ ⊥ hi
  rwa [Submodule.baseChange_top, Submodule.baseChange_bot, map₂_span_singleton_eq_map,
    Submodule.map_top, range_eq_bot, intermediate_top, intermediate_bot, map₂_span_singleton_eq_map,
    sup_eq_right] at he

end LinearMap

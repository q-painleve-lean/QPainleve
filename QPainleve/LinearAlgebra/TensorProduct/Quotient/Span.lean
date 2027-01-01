/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Basic
public import Mathlib.RingTheory.IsTensorProduct
import TauCeti.RingTheory.TensorProduct.BaseChange.Kernel

/-! # Scalar extension on quotients in a commutative square -/

public section

open Submodule TensorProduct LinearMap

namespace Submodule

variable {R M N : Type*} [Ring R] (S : Type*) [Ring S] [SMul R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] (f : M →ₗ[R] N) (P : Submodule R M)

/-- Map a quotient to the quotient by the span of the image over a
larger ring, without assuming that the ambient map is a base change. -/
noncomputable def toSpanQuotient : (M ⧸ P) →ₗ[R] (N ⧸ span S (f '' P)) :=
  P.liftQ (((span S (f '' P)).mkQ.restrictScalars R).comp f) fun _ hm ↦
    (Quotient.mk_eq_zero _).mpr (subset_span (Set.mem_image_of_mem f hm))

@[simp] theorem toSpanQuotient_mk (m : M) :
    toSpanQuotient S f P (Quotient.mk m) = Quotient.mk (f m) := by rfl

end Submodule

namespace IsBaseChange

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N} {P : Submodule R M} {Q : Submodule S N}
    {g : (M ⧸ P) →ₗ[R] (N ⧸ Q)}

/-- In a square of quotient projections over a scalar extension, the
bottom map exhibits a scalar extension exactly when the image of the
source submodule spans the target submodule. No flatness is required. -/
theorem quotient_iff_span_image_eq (hf : IsBaseChange S f)
    (h : ∀ m, g (Submodule.Quotient.mk m) = Submodule.Quotient.mk (f m)) :
    IsBaseChange S g ↔ span S (f '' P) = Q := by
  constructor
  · intro hg
    simpa only [ker_mkQ] using
      (hf.ker_eq_span_image_ker_of_surjective hg P.mkQ_surjective Q.mkQ
        (fun m ↦ (h m).symm)).symm
  · intro he
    rw [hf.span_image_eq_map_baseChange] at he
    refine of_equiv ((quotientBaseChangeEquiv S P).trans
      (Quotient.equiv _ Q hf.equiv he)) ?_
    intro y
    obtain ⟨m, rfl⟩ := P.mkQ_surjective y
    rw [mkQ_apply]
    rw [LinearEquiv.trans_apply, quotientBaseChangeEquiv_tmul_mk, h, Quotient.equiv_apply,
      mapQ_apply, LinearEquiv.coe_toLinearMap, equiv_tmul, one_smul]

end IsBaseChange

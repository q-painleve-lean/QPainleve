/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.TensorProduct.Quotient.BaseChange

/-! # Quotient comparison for a submodule and its extended span -/

public noncomputable section

open Submodule TensorProduct

namespace IsBaseChange

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N}
    {P : Submodule R M} {Q : Submodule S N}
    (hf : IsBaseChange S f)
    (he : span S (f '' P) = Q)

include hf in
/-- Injectivity on quotient classes suffices to recover the original submodule. -/
theorem comap_span_image_eq_of_injective
    (hi : Function.Injective (TensorProduct.mk R S (M ⧸ P) 1)) :
    ((span S (f '' P)).restrictScalars R).comap f = P :=
  let e := ((P.baseChangeQuotientEquiv hf.equiv (N' := span S (f '' P)) (by
    rw [restrictScalars_self, restrictScalars_self,
      ← hf.span_image_eq_map_baseChange])).restrictScalars R).trans
    (Submodule.Quotient.restrictScalarsEquiv R (span S (f '' P))).symm
  (Submodule.eq_comap_of_mkQ_apply_eq_of_injective (f := f)
    (c := e.toLinearMap.comp (TensorProduct.mk R S (M ⧸ P) 1))
    (fun x ↦ by
      simp [e, Submodule.Quotient.restrictScalarsEquiv_symm_mk, -LinearMap.restrictScalars_self])
    (e.injective.comp hi)).symm

variable (hb : Function.Bijective (TensorProduct.mk R S (M ⧸ P) 1))

/-- If every tensor class has a unique representative over the original ring,
extension induces an equivalence of the two quotients over that ring. -/
def quotientEquivOfBijective : (M ⧸ P) ≃ₗ[R] (N ⧸ Q) :=
  (LinearEquiv.ofBijective _ hb).trans
    ((P.baseChangeQuotientEquiv hf.equiv (N' := Q) (by
      rw [restrictScalars_self, restrictScalars_self,
        ← hf.span_image_eq_map_baseChange, he])).restrictScalars R)

@[simp] theorem quotientEquivOfBijective_mk (x : M) :
    hf.quotientEquivOfBijective he hb (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (f x) := by
  simp [quotientEquivOfBijective, -LinearMap.restrictScalars_self]

/-- The comparison commutes with the quotient maps for nested submodules. -/
theorem quotientEquivOfBijective_factor {P' : Submodule R M} {Q' : Submodule S N}
    (he' : span S (f '' P') = Q')
    (hb' : Function.Bijective (TensorProduct.mk R S (M ⧸ P') 1))
    (h : P ≤ P') (k : Q ≤ Q') (x : M ⧸ P) :
    hf.quotientEquivOfBijective he' hb' (factor h x) =
      factor k (hf.quotientEquivOfBijective he hb x) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P x
  rw [quotientEquivOfBijective_mk]
  exact hf.quotientEquivOfBijective_mk he' hb' x

end IsBaseChange

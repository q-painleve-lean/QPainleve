/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Subquotient
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Vanishing of an induced map on a subquotient

To test the vanishing of the extended map it suffices to compare the
extended source numerator with the extended target denominator. Only the
target numerator needs to remain embedded under extension of scalars.
-/

public section

open scoped TensorProduct

namespace Submodule.Subquotient

section

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P Q : Submodule R M} {P' Q' : Submodule R N}
  (f : M →ₗ[R] N) (hp : P ≤ P'.comap f) (hq : Q ≤ Q'.comap f)

/-- A subquotient map vanishes precisely when the original map takes
the source numerator into the target denominator. -/
theorem map_eq_zero_iff :
    map f hp hq = 0 ↔ P.map f ≤ Q' := by
  rw [map_le_iff_le_comap]
  constructor
  · intro h x hx
    apply (mk_eq_zero_iff (q := Q') (⟨f x, hp hx⟩ : P')).mp
    rw [← map_mk f hp hq (⟨x, hx⟩ : P), h]
    rfl
  · intro h
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ x
    rw [map_mk]
    exact (mk_eq_zero_iff _).mpr (h x.property)

end

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P Q : Submodule R M} {P' Q' : Submodule R N}
  (f : M →ₗ[R] N) (hp : P ≤ P'.comap f) (hq : Q ≤ Q'.comap f)

/-- Vanishing after extension of scalars can be read on the images of
the original submodules, even if the source numerator fails to stay embedded. -/
theorem baseChange_map_eq_zero_iff {S : Type*} [CommRing S] [Algebra R S]
    (hi : Function.Injective (P'.subtype.lTensor S)) (h : Q' ≤ P' ∨ P' ≤ Q') :
    (map f hp hq).baseChange S = 0 ↔ (P.baseChange S).map (f.baseChange S) ≤ Q'.baseChange S := by
  rw [map_le_iff_le_comap, baseChange_le_iff_le_comap]
  have he (x : P) :
      (map f hp hq).baseChange S ((1 : S) ⊗ₜ[R] Quotient.mk x) = 0 ↔
        f.baseChange S ((1 : S) ⊗ₜ[R] (x : M)) ∈ Q'.baseChange S := by
    rw [← (baseChangeSubquotientEquiv hi h).map_eq_zero_iff, LinearMap.baseChange_tmul,
      map_mk, baseChangeSubquotientEquiv_tmul_mk, mk_eq_zero_iff, LinearMap.baseChange_tmul]
  constructor
  · intro hzero x hx
    exact (he ⟨x, hx⟩).mp (by rw [hzero]; rfl)
  · intro hle
    apply LinearMap.ext_one_tmul
    intro x
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ x
    exact (he x).mpr (hle x.property)

end Submodule.Subquotient

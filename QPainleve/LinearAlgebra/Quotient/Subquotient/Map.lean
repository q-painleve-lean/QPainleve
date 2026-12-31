/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient

/-! # Semilinear maps and linear equivalences of subquotients -/

public section

namespace Submodule

section

variable {R S M N : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N] {σ : R →+* S}
    {P Q : Submodule R M} {P' Q' : Submodule S N}
    (f : M →ₛₗ[σ] N) (hp : P ≤ P'.comap f) (hq : Q ≤ Q'.comap f)

/-- A semilinear map preserving both submodules descends to the subquotient,
without any surjectivity condition on the scalar homomorphism. -/
noncomputable def Subquotient.mapₛₗ : P.Subquotient Q →ₛₗ[σ] P'.Subquotient Q' :=
  mapQ _ _ (f.restrict fun _ hx ↦ hp hx) fun _ hx ↦ hq hx

@[simp] theorem Subquotient.mapₛₗ_mk (x : P) :
    Subquotient.mapₛₗ f hp hq (Quotient.mk x) = Quotient.mk (⟨f x, hp x.property⟩ : P') := by
  rfl

end

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Mapping an interval along a linear map whose kernel lies in the
denominator preserves the subquotient. -/
noncomputable def Subquotient.mapEquivOfKerLe {N : Type*} [AddCommGroup N] [Module R N]
    (P : Submodule R M) {Q : Submodule R M} (f : M →ₗ[R] N) (h : LinearMap.ker f ≤ Q) :
    P.Subquotient Q ≃ₗ[R] (P.map f).Subquotient (Q.map f) :=
  LinearEquiv.ofBijective
    (Subquotient.map f (le_comap_map _ _) (le_comap_map _ _)) (by
      constructor
      · rw [Subquotient.map_injective_iff, comap_map_eq, sup_eq_left.mpr h]
        exact inf_le_right
      · rw [Subquotient.map_surjective_iff]
        exact le_sup_left)

/-- The comparison has the usual induced map as its forward linear map. -/
@[simp] theorem Subquotient.coe_mapEquivOfKerLe {N : Type*} [AddCommGroup N] [Module R N]
    (P : Submodule R M) {Q : Submodule R M} (f : M →ₗ[R] N) (h : LinearMap.ker f ≤ Q) :
    (mapEquivOfKerLe P f h).toLinearMap =
      map f (le_comap_map f P) (le_comap_map f Q) := by
  rfl

@[simp] theorem Subquotient.mapEquivOfKerLe_mk {N : Type*} [AddCommGroup N] [Module R N]
    {P Q : Submodule R M} (f : M →ₗ[R] N) (h : LinearMap.ker f ≤ Q)
    (x : P) : mapEquivOfKerLe P f h (Quotient.mk x) =
      Quotient.mk (⟨f x, mem_map_of_mem x.property⟩ : P.map f) := by
  rw [← LinearEquiv.coe_toLinearMap, coe_mapEquivOfKerLe, map_mk]

@[simp] theorem Subquotient.mapEquivOfKerLe_symm_mk {N : Type*} [AddCommGroup N] [Module R N]
    {P Q : Submodule R M} (f : M →ₗ[R] N) (h : LinearMap.ker f ≤ Q)
    (x : P) : (mapEquivOfKerLe P f h).symm
      (Quotient.mk (⟨f x, mem_map_of_mem x.property⟩ : P.map f)) = Quotient.mk x := by
  rw [← mapEquivOfKerLe_mk f h x, LinearEquiv.symm_apply_apply]

namespace Subquotient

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

end Subquotient

end Submodule

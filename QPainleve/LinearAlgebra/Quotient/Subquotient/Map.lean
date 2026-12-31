/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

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

/-- The induced map vanishes precisely when the numerator maps into
the target denominator. In particular this test is independent of the
other two bounds. -/
theorem Subquotient.mapₛₗ_eq_zero_iff :
    mapₛₗ f hp hq = 0 ↔ P ≤ Q'.comap f := by
  rw [LinearMap.ext_iff, Submodule.Quotient.forall]
  simp only [LinearMap.zero_apply, mapₛₗ_mk, mk_eq_zero_iff, Subtype.forall]
  rfl

end

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Over the identity ring homomorphism the induced semilinear map is the linear map. -/
@[simp] theorem Subquotient.mapₛₗ_eq_map {N : Type*} [AddCommGroup N] [Module R N]
    {P Q : Submodule R M} {P' Q' : Submodule R N}
    (f : M →ₗ[R] N) (hp : P ≤ P'.comap f) (hq : Q ≤ Q'.comap f) :
    Subquotient.mapₛₗ f hp hq = Subquotient.map f hp hq := by
  ext x
  simp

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

variable {N : Type*} [AddCommGroup N] [Module R N] {P Q : Submodule R N}
    (f : M →ₗ[R] N) (h : Q ≤ P) (hp : P ≤ Q ⊔ f.range)

/-- Taking preimages preserves a subquotient when the range of the map
fills the numerator modulo the denominator. The map need not be injective. -/
noncomputable def comapEquivOfLeSup :
    (P.comap f).Subquotient (Q.comap f) ≃ₗ[R] P.Subquotient Q :=
  (mapEquivOfKerLe (P.comap f) f (LinearMap.ker_le_comap (p := Q) f)).trans <|
    (subquotientEquivOfEq _ _ _ _ ((map_comap_eq f Q).trans (inf_comm _ _))
      ((map_comap_eq f P).trans (inf_comm _ _))).trans <|
      infSubquotientEquivOfLeSup h hp

@[simp] theorem comapEquivOfLeSup_mk (x : P.comap f) :
    comapEquivOfLeSup f h hp (Quotient.mk x) = Quotient.mk (⟨f x, x.property⟩ : P) := by
  rw [comapEquivOfLeSup, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    mapEquivOfKerLe_mk, subquotientEquivOfEq_mk, infSubquotientEquivOfLeSup_apply_mk]
  rfl

@[simp] theorem comapEquivOfLeSup_symm_mk (x : M) (hx : f x ∈ P) :
    (comapEquivOfLeSup f h hp).symm (Quotient.mk (⟨f x, hx⟩ : P)) =
      Quotient.mk (⟨x, hx⟩ : P.comap f) := by
  rw [LinearEquiv.symm_apply_eq, comapEquivOfLeSup_mk]

@[simp] theorem coe_comapEquivOfLeSup :
    (comapEquivOfLeSup f h hp).toLinearMap = map f le_rfl le_rfl := by
  ext x
  simp

end Subquotient

end Submodule

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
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

end Submodule

namespace LinearMap

open Submodule

section

variable {R M V W : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W] {P : Submodule R V} {P' : Submodule R W}
    (b : M →ₗ[R] V →ₗ[R] W) (hp : ∀ x, P ≤ P'.comap (b x))

/-- Restrict the second argument and the codomain of a bilinear map. -/
noncomputable def restrict₂ : M →ₗ[R] P →ₗ[R] P' :=
  (b.domRestrict₂ P).codRestrict₂ P'.subtype P'.injective_subtype
    (fun x y ↦ by rw [domRestrict₂_apply, range_subtype]; exact hp x y.property)

@[simp] theorem coe_restrict₂_apply (x : M) (y : P) :
    (b.restrict₂ hp x y : W) = b x y := by
  rw [← Submodule.subtype_apply, restrict₂, codRestrict₂_apply, domRestrict₂_apply]

end

variable {R M V W : Type*} [CommRing R]
    [AddCommMonoid M] [Module R M] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {P Q : Submodule R V} {P' Q' : Submodule R W}
    (b : M →ₗ[R] V →ₗ[R] W) (hp : ∀ x, P ≤ P'.comap (b x))
    (hq : ∀ x, P ⊓ Q ≤ Q'.comap (b x))

/-- A bilinear map preserving the numerators and their intersections with
the denominators induces a bilinear map on the subquotients. -/
noncomputable def subquotient₂ : M →ₗ[R] P.Subquotient Q →ₗ[R] P'.Subquotient Q' :=
  mapQLinear (Q.comap P.subtype) (Q'.comap P'.subtype) ∘ₗ
    (b.restrict₂ hp).codRestrict _ (fun x y hy ↦ by
      change (b.restrict₂ hp x y : W) ∈ Q'
      rw [coe_restrict₂_apply]
      exact hq x ⟨y.property, hy⟩)

@[simp] theorem subquotient₂_apply (x : M) (y : P) :
    b.subquotient₂ hp hq x (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (⟨b x y, hp x y.property⟩ : P') := by
  unfold subquotient₂
  apply congrArg Submodule.Quotient.mk
  apply P'.injective_subtype
  exact b.coe_restrict₂_apply hp x y

end LinearMap

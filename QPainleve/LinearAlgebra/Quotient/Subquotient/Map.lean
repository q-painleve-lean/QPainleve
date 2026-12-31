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

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {T : M →ₗ[R] N} {P Q : Submodule R M} {P' Q' : Submodule R N}
    (hinj : ∀ f : P.Subquotient Q →ₗ[R] P'.Subquotient Q',
      Function.Surjective f → Function.Injective f)
    (hQ : Q ≤ Q'.comap T) (hP : P.map T = P')

include hinj hQ hP

/-- If surjective maps between the subquotients are injective, a map
taking P onto P' and Q into Q' reflects membership in Q' on P. -/
theorem inf_comap_le_of_injective_of_surjective_subquotient : P ⊓ Q'.comap T ≤ Q := by
  have hp := map_le_iff_le_comap.mp hP.le
  have hs : Function.Surjective (Subquotient.map T hp hQ) :=
    (Subquotient.map_surjective_iff ..).mpr (hP.ge.trans le_sup_left)
  exact (Subquotient.map_injective_iff ..).mp (hinj _ hs)

/-- If every surjection between the subquotients is injective, surjectivity
on the upper terms descends to the lower terms. -/
theorem map_eq_of_injective_of_surjective_subquotient (hle : Q' ≤ P') : Q.map T = Q' := by
  have hi := inf_comap_le_of_injective_of_surjective_subquotient hinj hQ hP
  refine le_antisymm (map_le_iff_le_comap.mpr hQ) ?_
  rw [← inf_eq_right.mpr hle, ← hP, map_inf_eq_map_inf_comap]
  exact map_mono hi

end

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

/-- A semilinear map of subquotients vanishes exactly when the numerator
maps into the target denominator. -/
@[simp] theorem Subquotient.mapₛₗ_eq_zero_iff :
    Subquotient.mapₛₗ f hp hq = 0 ↔ P ≤ Q'.comap f := by
  rw [LinearMap.ext_iff, (Q.comap P.subtype).mkQ_surjective.forall]
  simp only [mkQ_apply, Subquotient.mapₛₗ_mk, LinearMap.zero_apply,
    Subquotient.mk_eq_zero_iff, Subtype.forall]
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

/-- A subquotient map vanishes precisely when the original map takes
the source numerator into the target denominator. -/
@[simp] theorem Subquotient.map_eq_zero_iff {N : Type*} [AddCommGroup N] [Module R N]
    {P Q : Submodule R M} {P' Q' : Submodule R N}
    (f : M →ₗ[R] N) (hp : P ≤ P'.comap f) (hq : Q ≤ Q'.comap f) :
    Subquotient.map f hp hq = 0 ↔ P.map f ≤ Q' := by
  rw [← Subquotient.mapₛₗ_eq_map, Subquotient.mapₛₗ_eq_zero_iff, map_le_iff_le_comap]

/-- Mapping an interval along a linear map whose kernel on the sum of the endpoints
lies in the denominator preserves the subquotient. -/
noncomputable def Subquotient.mapEquivOfKerLe {N : Type*} [AddCommGroup N] [Module R N]
    (P : Submodule R M) {Q : Submodule R M} (f : M →ₗ[R] N) (h : LinearMap.ker f ⊓ (P ⊔ Q) ≤ Q) :
    P.Subquotient Q ≃ₗ[R] (P.map f).Subquotient (Q.map f) :=
  LinearEquiv.ofBijective
    (Subquotient.map f (le_comap_map _ _) (le_comap_map _ _)) (by
      constructor
      · rw [Subquotient.map_injective_iff, comap_map_eq, inf_comm]
        exact (inf_le_inf_left _ (show P ≤ P ⊔ Q from le_sup_left)).trans (by
          rw [sup_inf_assoc_of_le _ le_sup_right, sup_eq_left.mpr h])
      · rw [Subquotient.map_surjective_iff]
        exact le_sup_left)

/-- The comparison has the usual induced map as its forward linear map. -/
@[simp] theorem Subquotient.coe_mapEquivOfKerLe {N : Type*} [AddCommGroup N] [Module R N]
    (P : Submodule R M) {Q : Submodule R M} (f : M →ₗ[R] N) (h : LinearMap.ker f ⊓ (P ⊔ Q) ≤ Q) :
    (mapEquivOfKerLe P f h).toLinearMap =
      map f (le_comap_map f P) (le_comap_map f Q) := by
  rfl

@[simp] theorem Subquotient.mapEquivOfKerLe_mk {N : Type*} [AddCommGroup N] [Module R N]
    {P Q : Submodule R M} (f : M →ₗ[R] N) (h : LinearMap.ker f ⊓ (P ⊔ Q) ≤ Q)
    (x : P) : mapEquivOfKerLe P f h (Quotient.mk x) =
      Quotient.mk (⟨f x, mem_map_of_mem x.property⟩ : P.map f) := by
  rw [← LinearEquiv.coe_toLinearMap, coe_mapEquivOfKerLe, map_mk]

@[simp] theorem Subquotient.mapEquivOfKerLe_symm_mk {N : Type*} [AddCommGroup N] [Module R N]
    {P Q : Submodule R M} (f : M →ₗ[R] N) (h : LinearMap.ker f ⊓ (P ⊔ Q) ≤ Q)
    (x : P) : (mapEquivOfKerLe P f h).symm
      (Quotient.mk (⟨f x, mem_map_of_mem x.property⟩ : P.map f)) = Quotient.mk x := by
  rw [← mapEquivOfKerLe_mk f h x, LinearEquiv.symm_apply_apply]

end Submodule

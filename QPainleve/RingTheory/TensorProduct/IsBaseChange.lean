/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-! # Composition and cancellation of base change maps -/

public section

open Function LinearMap

/-- In a pushout square, scalar extension can be tested after
restricting the source and target along the parallel sides. -/
theorem LinearMap.isBaseChange_restrictScalars_iff_of_isPushout
    {R S R' S' M N : Type*} [CommSemiring R] [CommSemiring S] [CommRing R'] [CommRing S']
    [Algebra R S] [Algebra R R'] [Algebra R S'] [Algebra S S'] [Algebra R' S']
    [IsScalarTower R S S'] [IsScalarTower R R' S'] [Algebra.IsPushout R R' S S']
    [AddCommGroup M] [Module R M] [Module R' M] [IsScalarTower R R' M]
    [AddCommMonoid N] [Module R N] [Module S N] [Module R' N] [Module S' N]
    [IsScalarTower S S' N] [IsScalarTower R' S' N] [IsScalarTower R S N] [IsScalarTower R R' N]
    (f : M →ₗ[R'] N) :
    IsBaseChange S (f.restrictScalars R) ↔ IsBaseChange S' f :=
  ⟨IsBaseChange.of_restrictScalars (TensorProduct.isBaseChange _ _ _).restrictScalars_of_isPushout,
    fun hf ↦ hf.restrictScalars_of_isPushout⟩

/-- If the image of the first map spans, a composite exhibits a base change
precisely when the first map does and the second map is an isomorphism. -/
theorem IsBaseChange.comp_iff_of_span_range_eq_top
    {R S M N P : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module S N]
    [IsScalarTower R S N] [AddCommMonoid P] [Module R P] [Module S P]
    [IsScalarTower R S P] {f : M →ₗ[R] N} {g : N →ₗ[S] P}
    (hf : Submodule.span S (Set.range f) = ⊤) :
    IsBaseChange S ((g.restrictScalars R).comp f) ↔ IsBaseChange S f ∧ Bijective g := by
  have hs : Surjective (f.liftBaseChange S) := by
    rwa [← range_eq_top, range_liftBaseChange, LinearMap.coe_range]
  rw [IsBaseChange.iff_liftBaseChange_bijective, ← comp_liftBaseChange,
    IsBaseChange.iff_liftBaseChange_bijective, LinearMap.coe_comp]
  exact ⟨fun h ↦ ⟨⟨h.1.of_comp, hs⟩, h.1.of_comp_right hs, h.2.of_comp⟩,
    fun h ↦ h.2.comp h.1⟩

namespace IsBaseChange

section

open Submodule

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f)

include hf

/-- Restriction to an image span gives base change if tensoring preserves the inclusion. -/
theorem restrict_of_injective_of_eq_span {U : Submodule R M} {V : Submodule S N}
    {g : U →ₗ[R] V} (hg : ∀ x, (g x : N) = f x)
    (hi : Function.Injective (U.subtype.lTensor S)) (he : V = span S (f '' U)) :
    IsBaseChange S g :=
  (restrict_iff_injective_and_injOn_and_eq_span hg).mpr
    ⟨hi, hf.liftBaseChange_injective.injOn, he⟩

variable {ι : Sort*} (P : ι → Submodule R M)

/-- The extension of a simultaneous bound agrees with imposing each
extended bound separately precisely when the tensor product commutes
with this intersection as an image. -/
theorem span_image_iInf_eq_iff :
    span S (f '' (⨅ i, P i : Submodule R M)) = ⨅ i, span S (f '' P i) ↔
      (⨅ i, P i).baseChange S = ⨅ i, (P i).baseChange S := by
  simp_rw [hf.span_image_eq_map_baseChange]
  exact ((orderIsoMapComap hf.equiv).map_iInf (fun i ↦ (P i).baseChange S) ▸
    (orderIsoMapComap hf.equiv).injective.eq_iff)

/-- Restrict a scalar extension to simultaneous bounds when the intersection
stays embedded and its image spans the intersection of the extended bounds. -/
theorem restrict_iInf_of_span_image_eq_of_injective
    (he : span S (f '' (⨅ i, P i : Submodule R M)) = ⨅ i, span S (f '' P i))
    (hi : Function.Injective ((⨅ i, P i).subtype.lTensor S))
    {Q : ι → Submodule S N}
    (hQ : ∀ i, Q i = span S (f '' P i)) :
    IsBaseChange S (f.restrict (p := ⨅ i, P i)
      (q := (⨅ i, Q i).restrictScalars R) (by
        intro x hx
        rw [restrictScalars_mem, mem_iInf]
        intro i
        rw [hQ]
        exact subset_span ⟨x, (mem_iInf _).mp hx i, rfl⟩)) := by
  exact hf.restrict_of_injective_of_eq_span (fun _ ↦ rfl) hi
    ((iInf_congr hQ).trans he.symm)

end

variable {R S A B M N P Q : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring A]
    [CommSemiring B] [Algebra R S] [Algebra R A] [Algebra S B] [Algebra A B]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module S N]
    [IsScalarTower R S N] [AddCommMonoid P] [Module R P] [Module A P] [IsScalarTower R A P]
    [AddCommMonoid Q] [Module S Q] [Module A Q] [Module B Q]
    [IsScalarTower S B Q] [IsScalarTower A B Q]
    {f : M →ₗ[R] N} {p : M →ₗ[R] P} {q : N →ₗ[S] Q} {g : P →ₗ[A] Q}

/-- In a commutative square with top map `f`, bottom map `g` and vertical
maps `p` and `q`, if `f`, `p` and `q` exhibit scalar extension, so does `g`.
The square of scalars need not be a pushout. -/
theorem of_commSq (hf : IsBaseChange S f) (hp : IsBaseChange A p) (hq : IsBaseChange B q)
    (h : ∀ r, algebraMap A B (algebraMap R A r) = algebraMap S B (algebraMap R S r))
    (he : ∀ m, g (p m) = q (f m)) : IsBaseChange B g := by
  let := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S B := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R A B := .of_algebraMap_eq fun r ↦ (h r).symm
  let := Module.compHom Q (algebraMap R B)
  have := IsScalarTower.of_compHom R B Q
  have := IsScalarTower.to₁₂₄ R S B Q
  have := IsScalarTower.to₁₂₄ R A B Q
  apply hp.of_comp
  rw [show (g.restrictScalars R).comp p = (q.restrictScalars R).comp f from LinearMap.ext he]
  exact hf.comp hq

end IsBaseChange

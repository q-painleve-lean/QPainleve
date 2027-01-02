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

/-- Passing to a localization of the source does not change the
universal property of extension of scalars to an algebra where the
denominators are already units. -/
theorem IsBaseChange.comp_iff_of_isLocalizedModule
    {R S M N V : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid V] [Module R V] [Module S V] [IsScalarTower R S V]
    (D : Submonoid R) (f : M →ₗ[R] N)
    [IsLocalizedModule D f] (g : N →ₗ[R] V)
    (hD : ∀ d : D, IsUnit (algebraMap R S d)) :
    IsBaseChange S (g.comp f) ↔ IsBaseChange S g := by
  constructor
  · intro h
    apply IsBaseChange.of_lift_unique
    intro Q _ _ _ _ k
    refine ⟨h.lift (k.comp f), IsLocalizedModule.ext D f
      (fun d ↦ (hD d).algebraMap_of_algebraMap (Algebra.lsmul R (A := S) R Q).toLinearMap
        (map_one (Algebra.lsmul R (A := S) R Q))) ?_, ?_⟩
    · rw [LinearMap.comp_assoc, h.lift_comp]
    · intro l hl
      apply h.algHom_ext'
      rw [h.lift_comp, ← LinearMap.comp_assoc, hl]
  · intro h
    apply IsBaseChange.of_lift_unique
    intro Q _ _ _ _ k
    obtain ⟨l, hl, huniq⟩ := IsLocalizedModule.is_universal D f k
      (fun d ↦ (hD d).algebraMap_of_algebraMap (Algebra.lsmul R (A := S) R Q).toLinearMap
        (map_one (Algebra.lsmul R (A := S) R Q)))
    refine ⟨h.lift l, ?_, fun u he ↦ h.algHom_ext' _ _ ?_⟩
    · dsimp only
      rw [← LinearMap.comp_assoc, h.lift_comp, hl]
    · rw [h.lift_comp]
      exact huniq _ (by dsimp only; rw [LinearMap.comp_assoc, he])

namespace IsBaseChange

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

section

variable {R S M N P : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module S N]
    [IsScalarTower R S N] [AddCommMonoid P] [Module S P] {f : M →ₗ[R] N}

/-- Having extended the source, it suffices to check a semiconjugacy
relation on its original generators. -/
theorem semiconj_comp_iff (hf : IsBaseChange S f) {a : M → M} {b : Module.End S N}
    (hab : Semiconj f a b) (g : N →ₗ[S] P) (c : Module.End S P) :
    Semiconj (g ∘ f) a c ↔ Semiconj g b c := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_left hab⟩
  have he : g.comp b = c.comp g := by
    apply hf.algHom_ext
    intro x
    rw [LinearMap.comp_apply, ← hab x]
    exact h x
  exact LinearMap.congr_fun he

end

end IsBaseChange

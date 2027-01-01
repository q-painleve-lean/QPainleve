/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-! # Recognizing a localization by the span of an injection -/

public section

open LinearMap Submodule

variable {R A M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (S : Submonoid R) [IsLocalization S A]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [Module A N] [IsScalarTower R A N]

/-- An injection exhibits a module localization exactly when its image
generates the target over the localized ring. -/
theorem LinearMap.isLocalizedModule_iff_span_range_eq_top (f : M →ₗ[R] N)
    (hf : Function.Injective f) :
    IsLocalizedModule S f ↔ span A (Set.range f) = ⊤ := by
  constructor
  · intro h
    simpa only [Set.image_univ] using
      span_eq_top_of_isLocalizedModule A S f (Submodule.span_univ (R := R))
  · intro h
    rw [← f.subtype_comp_rangeRestrict]
    exact (IsLocalizedModule.comp_iff_of_bijective_right S f.rangeRestrict
      ⟨f.injective_rangeRestrict_iff.mpr hf, f.surjective_rangeRestrict⟩).mpr
      ((LinearMap.range f).isLocalizedModule_subtype_of_span_eq_top S (F := A) h)

/-- A map on localized modules is bijective when it agrees, on modules of
representatives, with a bijection. The localization maps may have kernels. -/
theorem IsLocalizedModule.bijective_of_comp_eq
    {P Q : Type*} [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
    (i : M →ₗ[R] P) (j : N →ₗ[R] Q) [IsLocalizedModule S i] [IsLocalizedModule S j]
    {f : M →ₗ[R] N} {g : P →ₗ[R] Q} (h : g ∘ₗ i = j ∘ₗ f) (hf : Function.Bijective f) :
    Function.Bijective g := by
  have he : g = IsLocalizedModule.map S i j f :=
    IsLocalizedModule.linearMap_ext S i j (h.trans (IsLocalizedModule.map_comp S i j f).symm)
  rw [he]
  exact ⟨IsLocalizedModule.map_injective S i j f hf.1,
    IsLocalizedModule.map_surjective S i j f hf.2⟩

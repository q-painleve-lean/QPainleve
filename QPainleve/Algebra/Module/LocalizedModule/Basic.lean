/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic

/-! # Transporting bijectivity through localization -/

public section

variable {R M N : Type*} [CommSemiring R] (S : Submonoid R)
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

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

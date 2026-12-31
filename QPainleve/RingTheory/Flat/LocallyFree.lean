/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.LocallyFree

/-! # Surjections between quotients of finite flat modules -/

public section

/-- In a pair of surjections between modules with finite flat endpoints of equal
rank at every maximal ideal, the second surjection is injective. -/
theorem Module.injective_of_surjective_of_rankAtStalk_eq {R X Y Z : Type*} [CommRing R]
    [AddCommGroup X] [Module R X] [Module.Finite R X] [Module.Flat R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    [Module.Finite R Z] [Module.Flat R Z] {π : X →ₗ[R] Y} {φ : Y →ₗ[R] Z}
    (hπ : Function.Surjective π) (hs : Function.Surjective φ)
    (hr : ∀ (m : Ideal R) [m.IsMaximal],
      Module.rankAtStalk X ⟨m, inferInstance⟩ = Module.rankAtStalk Z ⟨m, inferInstance⟩) :
    Function.Injective φ :=
  Function.Injective.of_comp_right (g := π)
    (Module.bijective_of_surjective_of_rankAtStalk_eq (φ := φ ∘ₗ π)
      (hs.comp hπ) hr).1 hπ

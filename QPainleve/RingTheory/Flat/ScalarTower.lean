/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.Localization
import TauCeti.RingTheory.Flat.TensorProduct

/-! # Flatness over the base after extending the top ring of scalars -/

public section

/-- Extending scalars along a flat algebra preserves flatness over a possibly
smaller base. No flatness of the intermediate ring over the base is needed. -/
theorem Module.Flat.of_isBaseChange_of_tower {R A B M N : Type*}
    [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module A M] [IsScalarTower R A M]
    [Module R N] [Module A N] [Module B N] [IsScalarTower A B N] [IsScalarTower R A N]
    [Module.Flat A B] [Module.Flat R M] {f : M →ₗ[A] N} (h : IsBaseChange B f) :
    Module.Flat R N := by
  have := Module.Flat.tensorProduct_of_flat (R := R) (B := A) (M := M) B
  exact Module.Flat.of_linearEquiv ((h.equiv.symm.restrictScalars A).restrictScalars R)

/-- Localizing an algebra module preserves flatness over the base ring. -/
theorem Module.Flat.of_isLocalizedModule_of_tower {R A M N : Type*}
    [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module A M] [IsScalarTower R A M]
    [Module R N] [Module A N] [IsScalarTower R A N] [Module.Flat R M]
    (S : Submonoid A) (f : M →ₗ[A] N) [IsLocalizedModule S f] : Module.Flat R N := by
  let : Module (Localization S) N := IsLocalizedModule.module S f
  let : IsScalarTower A (Localization S) N := IsLocalizedModule.isScalarTower_module S f
  exact of_isBaseChange_of_tower (IsLocalizedModule.isBaseChange S (Localization S) f)

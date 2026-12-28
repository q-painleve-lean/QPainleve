/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.Pure.Basic
import QPainleve.RingTheory.Localization.Module.Injective

/-! # Purity of a localization over a smaller ring -/

public section

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]

/-- Purity of a localization over the base ring can be tested on the
individual denominator actions over that ring. -/
theorem IsLocalizedModule.isPure_iff_forall (S : Submonoid A) (f : M →ₗ[A] N)
    [IsLocalizedModule S f] :
    (f.restrictScalars R).IsPure ↔ ∀ s : S, (Algebra.lsmul R R M (s : A)).IsPure := by
  constructor
  · intro h s
    rw [LinearMap.isPure_iff]
    intro P _ _
    exact (injective_lTensor_iff_forall S f P).mp (h.lTensor_injective P) s
  · intro h
    rw [LinearMap.isPure_iff]
    intro P _ _
    exact (injective_lTensor_iff_forall S f P).mpr fun s ↦ (h s).lTensor_injective P

/-- Purity of the map inverting a single parameter is equivalent to purity
of its action on the source. -/
theorem IsLocalizedModule.isPure_away_iff (a : A) (f : M →ₗ[A] N)
    [IsLocalizedModule (Submonoid.powers a) f] :
    (f.restrictScalars R).IsPure ↔ (Algebra.lsmul R R M a).IsPure := by
  simp only [LinearMap.isPure_iff, injective_lTensor_away_iff a f]

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic

/-! # Localization maps after tensoring over the base -/

public section

open TensorProduct

namespace IsLocalizedModule

variable {R A M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]

/-- After tensoring over the base, injectivity of the localization map is
equivalent to injectivity of the extended action of each denominator. -/
theorem injective_lTensor_iff_forall (S : Submonoid A) (f : M →ₗ[A] N)
    [IsLocalizedModule S f] (P : Type*) [AddCommMonoid P] [Module R P] :
    Function.Injective ((f.restrictScalars R).lTensor P) ↔
      ∀ a : S, Function.Injective ((Algebra.lsmul R R M (a : A)).lTensor P) := by
  rw [LinearMap.lTensor_inj_iff_rTensor_inj, ← AlgebraTensorModule.coe_rTensor,
    injective_iff_isRegular S]
  refine forall_congr' fun a ↦ ?_
  rw [LinearMap.lTensor_inj_iff_rTensor_inj]
  change Function.Injective (fun x : M ⊗[R] P ↦ (a : A) • x) ↔ _
  simp only [AlgebraTensorModule.smul_eq_lsmul_rTensor]

/-- For localization away from a single scalar it suffices to test that
scalar itself after tensoring. -/
theorem injective_lTensor_away_iff (a : A) (f : M →ₗ[A] N)
    [IsLocalizedModule (Submonoid.powers a) f] (P : Type*) [AddCommMonoid P] [Module R P] :
    Function.Injective ((f.restrictScalars R).lTensor P) ↔
      Function.Injective ((Algebra.lsmul R R M a).lTensor P) := by
  constructor
  · intro h
    exact (injective_lTensor_iff_forall (Submonoid.powers a) f P).mp h
      ⟨a, Submonoid.mem_powers _⟩
  · rw [LinearMap.lTensor_inj_iff_rTensor_inj, LinearMap.lTensor_inj_iff_rTensor_inj,
      ← AlgebraTensorModule.coe_rTensor]
    intro h
    apply injective_of_isSMulRegular_powers (r := a)
    intro x y he
    apply h
    simpa only [AlgebraTensorModule.smul_eq_lsmul_rTensor] using he

end IsLocalizedModule

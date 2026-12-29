/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Action of the parameter on the localization image

Passing to the image removes torsion without requiring the original module to be finite.
-/

public section

open Function Module Submodule

namespace IsLocalizedModule.Away

open LinearMap

variable {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N]
    (p : M →ₗ[R] N) (s : R) [IsLocalizedModule.Away s p]

/-- Multiplication by the parameter is surjective on the localization image
exactly when the original map already reaches every fraction. -/
theorem surjective_smul_range_iff :
    Surjective (fun y : range p ↦ s • y) ↔ Surjective p := by
  have hb : Bijective (fun y : N ↦ s • y) :=
    (Module.End.isUnit_iff _).mp (isUnit_algebraMap p s)
  constructor
  · intro h y
    obtain ⟨n, x, hx⟩ := surj p s y
    obtain ⟨z, hz⟩ := h.iterate n (p.rangeRestrict x)
    obtain ⟨w, hw⟩ := z.property
    refine ⟨w, ?_⟩
    rw [hw]
    apply hb.injective.iterate n
    rw [smul_iterate_apply] at hz
    rw [smul_iterate_apply, smul_iterate_apply, hx]
    exact congrArg Subtype.val hz
  · intro h y
    obtain ⟨z, hz⟩ := hb.surjective y
    exact ⟨⟨z, h z⟩, Subtype.ext hz⟩

variable (K : Type*) [CommSemiring K] [Algebra K R]
    [Module K N] [IsScalarTower K R N]

/-- The parameter acts injectively on the image, even in infinite dimension. -/
theorem injective_lsmul_range :
    Injective (Algebra.lsmul K K (range p) s) :=
  IsSMulRegular.submodule (range p) s
    (IsLocalizedModule.smul_injective p ⟨s, Submonoid.mem_powers s⟩)

include K s in
/-- If the localization image is Artinian, the parameter acts bijectively
on it and every fraction comes from the original module. -/
theorem surjective_of_isArtinian_range [IsArtinian K (range p)] : Surjective p :=
  (surjective_smul_range_iff p s).mp <|
    IsArtinian.surjective_of_injective_endomorphism _ (injective_lsmul_range p s K)

end IsLocalizedModule.Away

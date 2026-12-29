/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.LinearMap.Index
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Index of a parameter on the localization image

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
    induction n generalizing x with
    | zero => exact ⟨x, by simpa using hx.symm⟩
    | succ n ih =>
      obtain ⟨⟨z, w, rfl⟩, hw⟩ := h (p.rangeRestrict x)
      rw [pow_succ', mul_smul] at hx
      exact ih w (hb.injective (hx.trans (congrArg Subtype.val hw.symm)))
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

section Field

variable {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (p : M →ₗ[R] N) (s : R) [IsLocalizedModule.Away s p]
    (K : Type*) [Field K] [Algebra K R] [Module K N] [IsScalarTower K R N]

/-- The cokernel minus kernel before localization equals the cokernel dimension
on the torsion-free image. The latter is finite even if the image is infinite. -/
theorem neg_index_lsmul [Module K M] [IsScalarTower K R M]
    [Module.Finite K (ker (p.restrictScalars K))]
    [Module.Finite K (ker (Algebra.lsmul K K M s))]
    [Module.Finite K (M ⧸ range (Algebra.lsmul K K M s))] :
    Module.Finite K (range p ⧸ range (Algebra.lsmul K K (range p) s)) ∧
      -(Algebra.lsmul K K M s).index =
        finrank K (range p ⧸ range (Algebra.lsmul K K (range p) s)) := by
  let q := p.rangeRestrict.restrictScalars K
  have : Module.Finite K (ker q) := by
    rw [show ker q = ker (p.restrictScalars K) by ext; simp [q]]
    infer_instance
  have h : q ∘ₗ Algebra.lsmul K K M s = Algebra.lsmul K K (range p) s ∘ₗ q := by
    ext x
    exact map_smul p s x
  obtain ⟨_, hc, hi⟩ := finite_and_index_eq_of_surjective_intertwiner
    (show Surjective q from p.surjective_rangeRestrict) h
  exact ⟨hc, by rw [hi, index_of_injective (injective_lsmul_range p s K), neg_neg]⟩

end Field

end IsLocalizedModule.Away

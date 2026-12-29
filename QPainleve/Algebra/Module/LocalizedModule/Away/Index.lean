/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.LinearMap.Index
public import QPainleve.Algebra.Module.LocalizedModule.Away.Range

/-! # Index of a parameter on the localization image -/

public section

open Function Module Submodule LinearMap

namespace IsLocalizedModule.Away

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
  have hq : ker q = ker (p.restrictScalars K) := by
    unfold q
    rw [LinearMap.ker_restrictScalars, p.ker_rangeRestrict,
      LinearMap.ker_restrictScalars]
  have : Module.Finite K (ker q) := by
    rw [hq]
    infer_instance
  have h : q ∘ₗ Algebra.lsmul K K M s = Algebra.lsmul K K (range p) s ∘ₗ q := by
    ext x
    exact map_smul p s x
  obtain ⟨_, hc, hi⟩ := finite_and_index_eq_of_surjective_intertwiner
    (show Surjective q from p.surjective_rangeRestrict) h
  exact ⟨hc, by rw [hi, index_of_injective (injective_lsmul_range p s K), neg_neg]⟩

end IsLocalizedModule.Away

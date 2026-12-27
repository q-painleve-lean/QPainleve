/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.RingTheory.Flat.Reduced.ConstantRank
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Surjectivity from fibers at maximal ideals

For a map into a finite module, surjectivity can be checked over the residue
fields at maximal ideals. This is the closed-point form of the fiber criterion
in `TauCeti.RingTheory.LocalProperties.Fiber`.
-/

public section

namespace LinearMap

/-- A fiber fails to be surjective precisely on the support of the cokernel. -/
theorem notMem_support_cokernel_iff_surjective_baseChange {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (f : M →ₗ[R] N) (p : PrimeSpectrum R) :
    p ∉ Module.support R (N ⧸ range f) ↔
      Function.Surjective (f.baseChange p.asIdeal.ResidueField) := by
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
    not_nontrivial_iff_subsingleton, ← Submodule.baseChange_eq_top_iff_subsingleton,
    ← LinearMap.range_baseChange, LinearMap.range_eq_top]

open Module Function in
/-- At a single prime the expected cokernel rank forces maximal rank of the
fiber map. No condition on the other fibers is required. -/
theorem maximalRank_fiber_of_rankAtStalk_cokernel
    {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} [Module.Finite R M] [Module.Finite R N]
    [Projective R M] [Projective R N] [Projective R (N ⧸ range f)] (p : PrimeSpectrum R)
    (hc : rankAtStalk (N ⧸ range f) p = rankAtStalk N p - rankAtStalk M p) :
    Injective (f.baseChange p.asIdeal.ResidueField) ∨
      Surjective (f.baseChange p.asIdeal.ResidueField) := by
  by_cases hs : rankAtStalk (N ⧸ range f) p = 0
  · exact Or.inr ((f.notMem_support_cokernel_iff_surjective_baseChange p).mp
      ((rankAtStalk_eq_zero_iff_notMem_support p).mp hs))
  · left
    rw [← ker_eq_bot, ← Submodule.finrank_eq_zero]
    have he := f.finrank_fiber_quotient_range_add_finrank_fiber p
    simp only [rankAtStalk_eq] at hc hs
    omega

/-- A linear map into a finite module is surjective if it is surjective after
tensoring with the residue field of each maximal ideal. -/
theorem surjective_of_lTensor_residueField_maximal {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (f : M →ₗ[R] N) (h : ∀ (m : Ideal R) [m.IsMaximal],
      Function.Surjective (f.lTensor m.ResidueField)) :
    Function.Surjective f := by
  rw [← range_eq_top, ← Submodule.Quotient.subsingleton_iff,
    ← Module.support_eq_empty_iff (R := R)]
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  obtain ⟨m, hm, hpm⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
  let q : PrimeSpectrum R := ⟨m, hm.isPrime⟩
  apply (f.notMem_support_cokernel_iff_surjective_baseChange q).mpr (h m)
  exact Module.mem_support_mono (M := N ⧸ range f) (q := q) hpm hp

end LinearMap

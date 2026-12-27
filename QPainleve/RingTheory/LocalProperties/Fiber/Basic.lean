/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.LocalProperties.Fiber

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

/-- A linear map into a finite module is surjective if it is surjective after
tensoring with the residue field of each maximal ideal. -/
theorem surjective_of_lTensor_residueField_maximal {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (f : M →ₗ[R] N) (h : ∀ (m : Ideal R) [m.IsMaximal],
      Function.Surjective (f.lTensor m.ResidueField)) :
    Function.Surjective f := by
  let (m : {m : Ideal R // m.IsMaximal}) : m.val.IsMaximal := m.property
  refine (surjective_iff_forall_surjective_lTensor
    (P := fun m : {m : Ideal R // m.IsMaximal} ↦ m.val.ResidueField)
    (fun m hm ↦ ⟨⟨m, hm⟩,
      Ideal.smul_top_ne_top_of_le_ker_algebraMap m.ker_algebraMap_residueField.ge⟩) f).mpr ?_
  exact fun m ↦ @h m.val m.property

end LinearMap

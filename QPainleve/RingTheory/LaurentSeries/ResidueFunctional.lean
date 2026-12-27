/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.CoefficientDuality
import TauCeti.RingTheory.LaurentSeries.ContinuousDual.HahnModule

/-!
# Laurent representatives of bounded functionals

A functional vanishing on one lattice is continuous for the lattice topology.
The continuous dual of a scalar Hahn module reconstructs the representing
Laurent series even when the coefficient ring has zero divisors.
-/

public section

open scoped LaurentSeries
open HahnSeries

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommRing R]

/-- Every functional killing a lattice has a unique residue representative.
Only a bound on the test series is needed. -/
theorem existsUnique_residueForm_eq_of_lattice_le_ker {a : ℤ}
    (φ : Module.Dual R R⸨X⸩) (hφ : lattice R R a ≤ LinearMap.ker φ) :
    ∃! g : R⸨X⸩, residueForm R g = φ := by
  let : TopologicalSpace R := ⊥
  let : DiscreteTopology R := ⟨rfl⟩
  let l := φ.comp (HahnModule.ofLinearEquiv R).symm.toLinearMap
  have hc : Continuous l :=
    l.continuous_iff_exists_hahnModule_lattice_le_ker.mpr ⟨a, by
      intro f hf
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        HahnModule.ofLinearEquiv_symm_apply]
      exact LinearMap.mem_ker.mp (hφ ((TauCeti.HahnModule.of_mem_lattice_iff R R).mp
        (by rwa [Equiv.apply_symm_apply])))⟩
  obtain ⟨G, hG⟩ := (HahnModule.residueDualEquiv R R).surjective ⟨l, hc⟩
  let g : R⸨X⸩ := (HahnModule.of R).symm ((LinearMap.applyₗ (R := R) 1).hahnModuleMap G)
  have he : g • HahnModule.of R (single (0 : ℤ) (LinearMap.id : R →ₗ[R] R)) = G := by
    refine HahnModule.ext _ _ (funext fun n ↦ ?_)
    rw [HahnModule.coeff_smul_single_zero]
    apply (LinearMap.ringLmapEquivSelf R R R).injective
    simp [g]
  have hg : residueForm R g = φ := by
    apply LinearMap.ext
    intro f
    have hf : f • HahnModule.of R (single (0 : ℤ) (1 : R)) = HahnModule.of R f := by
      apply (HahnModule.of R).symm.injective
      rw [HahnSeries.of_symm_smul_of_eq_mul, HahnSeries.single_zero_one, mul_one,
        Equiv.symm_apply_apply]
    have hp := LaurentSeries.residueDual_smul_single_zero_smul_single_zero g f
      (LinearMap.id : R →ₗ[R] R) 1
    rw [he, hf, ← HahnModule.residueDualEquiv_apply, hG] at hp
    simpa [l, residueForm_apply, HahnModule.ofLinearEquiv_symm_apply] using hp.symm
  exact ⟨g, hg, fun y hy ↦ residueForm_nondegenerate.1.injective (hy.trans hg.symm)⟩

end TauCeti.LaurentSeries

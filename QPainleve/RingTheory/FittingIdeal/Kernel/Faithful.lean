/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import TauCeti.RingTheory.FittingIdeal.Determinant
import TauCeti.RingTheory.Ideal.Colon

/-! # Faithful solution modules and the zeroth Fitting ideal -/

public section

open Module TauCeti TensorProduct

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Projective R M]
    (d : M →ₗ[R] N) (S : Type*) [CommRing S] [Algebra R S]

local notation "C" => (Dual R M ⧸ range d.dualMap)

/-- The equations of the dual cokernel annihilate every solution, even
before imposing any bound on fibre dimensions. -/
theorem map_fittingIdeal_coker_dualMap_le_annihilator_ker :
    Ideal.map (algebraMap R S) (fittingIdeal R C 0) ≤ annihilator S (ker (d.baseChange S)) := by
  let q := d.dualMap.cokernelBaseChangeEquiv (S := S)
  rw [← fittingIdeal_baseChange, fittingIdeal_congr q]
  refine fittingIdeal_zero_le_annihilator.trans ?_
  intro r hr
  rw [Module.mem_annihilator]
  intro x
  apply Subtype.ext
  apply Module.eval_apply_injective S
  ext φ
  obtain ⟨ψ, rfl⟩ := (Module.Dual.baseChangeEvaluationEquiv (R := R)
    (M := M) (A := S)).surjective φ
  have he := Submodule.mem_annihilator_quotient_iff.mp hr ψ
  have hm := d.map_range_baseChange_dualMap_le (A := S) (Submodule.mem_map_of_mem he)
  have hz := (Submodule.mem_dualAnnihilator _).mp
    ((d.baseChange S).range_dualMap_le_dualAnnihilator_ker hm) x.val x.property
  rw [map_smul] at hz
  rw [Module.Dual.baseChangeEvaluationEquiv_apply]
  change (Module.Dual.baseChangeEvaluation ψ) (r • x.val) =
    (Module.Dual.baseChangeEvaluation ψ) 0
  rw [map_zero, map_smul]
  exact hz

/-- If solutions over an algebra act jointly surjectively on a target
faithful over the intermediate ring, its structure map kills the Fitting
ideal. No flatness or fibre bound is needed. -/
theorem fittingIdeal_coker_dualMap_le_ker_of_surjective
    (T : Type*) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    {V W : Type*} [AddCommMonoid V] [Module T V] [AddCommMonoid W] [Module T W]
    [Module S W] [IsScalarTower S T W] [FaithfulSMul S W]
    (f : ker (d.baseChange T) ⊗[T] V →ₗ[T] W) (hf : Function.Surjective f) :
    fittingIdeal R C 0 ≤ RingHom.ker (algebraMap R S) := by
  intro r hr
  have ha := d.map_fittingIdeal_coker_dualMap_le_annihilator_ker T
    (Ideal.mem_map_of_mem (algebraMap R T) hr)
  have hw := f.annihilator_le_of_surjective hf
    ((Module.isTorsionBy_iff_mem_annihilator T _).mp
      (TauCeti.isTorsionBy_tensorProduct_left (R := T) (N := V)
        ((Module.isTorsionBy_iff_mem_annihilator T _).mpr ha)))
  apply RingHom.mem_ker.mpr
  apply eq_of_smul_eq_smul (α := W)
  intro w
  rw [← algebraMap_smul T, ← IsScalarTower.algebraMap_apply R S T, zero_smul]
  exact Module.mem_annihilator.mp hw w

end LinearMap

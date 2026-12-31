/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Kernel
import QPainleve.LinearAlgebra.Dual.Annihilator
import QPainleve.LinearAlgebra.Dual.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import TauCeti.RingTheory.FittingIdeal.Determinant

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
  rw [Ideal.map_le_iff_le_comap]
  refine fittingIdeal_zero_le_annihilator.trans ?_
  intro r hr
  apply Module.mem_annihilator.mpr
  intro x
  apply Subtype.ext
  change algebraMap R S r • x.val = 0
  rw [algebraMap_smul]
  exact Submodule.smul_eq_zero_of_mem_annihilator_quotient_dual
    (d.range_dualMap_le_ker_baseChange_flip x.property) hr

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
  let := Module.addCommMonoidToAddCommGroup S (M := W)
  rw [RingHom.mem_ker, ← Ideal.mem_bot, ← Module.annihilator_eq_bot.mpr
    (inferInstance : FaithfulSMul S W), ← Module.comap_annihilator (R := T),
    Ideal.mem_comap, ← IsScalarTower.algebraMap_apply R S T]
  exact hw

end LinearMap

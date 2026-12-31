/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.BaseChange
public import TauCeti.RingTheory.Ideal.Colon

/-!
# Annihilators of modules presented by linear forms

A solution after extension of scalars pairs with the quotient of the dual by
the equations. Its annihilator therefore contains the annihilator of that
quotient. A single solution acting surjectively on a faithful target detects
vanishing of the latter ideal on the base.
-/

public section

open Function Module TensorProduct

namespace Submodule

variable {R T M : Type*} [CommRing R] [CommSemiring T] [Algebra R T]
    [AddCommGroup M] [Module R M] [Projective R M]
    {B : Submodule R (Dual R M)} {x : T ⊗[R] M}

/-- The annihilator of the quotient by a system of linear forms kills
every solution over every algebra, without finiteness of the system. -/
theorem smul_eq_zero_of_mem_annihilator_quotient_dual
    (hx : ∀ φ ∈ B, Module.Dual.baseChange T φ x = 0)
    {r : R} (hr : r ∈ Module.annihilator R (Dual R M ⧸ B)) : r • x = 0 := by
  suffices ∀ φ : Dual R M, Module.Dual.baseChange T φ (r • x) ∈ (⊥ : Ideal T) by
    simpa only [bot_smul, mem_bot] using
      (TauCeti.Module.Dual.forall_baseChange_apply_mem_iff _ _).mp this
  intro φ
  have h := hx _ (mem_annihilator_quotient_iff.mp hr φ)
  simpa only [LinearMap.map_smul_of_tower, map_smul, LinearMap.smul_apply, Ideal.mem_bot] using h

/-- A solution inducing a surjection on a target faithful over an
intermediate semiring forces the annihilator to vanish there. -/
theorem annihilator_quotient_dual_le_ker_of_surjective
    (S : Type*) [CommSemiring S] [Algebra R S] [Algebra S T] [IsScalarTower R S T]
    {V W : Type*} [AddCommMonoid V] [Module T V] [AddCommMonoid W] [Module T W]
    [Module S W] [IsScalarTower S T W] [FaithfulSMul S W]
    (hx : ∀ φ ∈ B, Module.Dual.baseChange T φ x = 0)
    (b : T ⊗[R] M →ₗ[T] V →ₗ[T] W) (hb : Surjective (b x)) :
    Module.annihilator R (Dual R M ⧸ B) ≤ RingHom.ker (algebraMap R S) := by
  intro r hr
  have hz : algebraMap R T r • x = 0 := by
    rw [algebraMap_smul, smul_eq_zero_of_mem_annihilator_quotient_dual hx hr]
  apply RingHom.mem_ker.mpr
  apply eq_of_smul_eq_smul (α := W)
  intro w
  obtain ⟨v, rfl⟩ := hb w
  rw [← algebraMap_smul T, ← IsScalarTower.algebraMap_apply R S T, zero_smul,
    ← LinearMap.smul_apply, ← map_smul, hz, map_zero, LinearMap.zero_apply]

end Submodule

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Kernel.Faithful
public import QPainleve.LinearAlgebra.TensorProduct.Bilinear
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! # The Fitting condition from a single surjective solution -/

public section

open Function Module TauCeti TensorProduct

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Projective R M]
    (d : M →ₗ[R] N) (S T : Type*) [CommRing S] [Algebra R S]
    [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

local notation "C" => (Dual R M ⧸ range d.dualMap)

/-- A single solution over `T` acting surjectively on a target faithful
over `S` forces the Fitting condition over `S`. No geometric hypotheses
or flatness are needed. -/
theorem fittingIdeal_le_ker_of_surjective_apply {V W : Type*}
    [AddCommMonoid V] [Module T V] [AddCommMonoid W] [Module T W] [Module S W]
    [IsScalarTower S T W] [FaithfulSMul S W] (b : T ⊗[R] M →ₗ[T] V →ₗ[T] W)
    {x : T ⊗[R] M} (hx : x ∈ ker (d.baseChange T)) (h : Surjective (b x)) :
    fittingIdeal R C 0 ≤ RingHom.ker (algebraMap R S) := by
  intro r hr
  have ha := d.map_fittingIdeal_coker_dualMap_le_annihilator_ker T
    (Ideal.mem_map_of_mem (algebraMap R T) hr)
  have he : algebraMap R T r • x = 0 := congrArg Subtype.val
    (Module.mem_annihilator.mp ha ⟨x, hx⟩)
  apply RingHom.mem_ker.mpr
  apply eq_of_smul_eq_smul (α := W)
  intro w
  obtain ⟨v, rfl⟩ := h w
  rw [← algebraMap_smul T, ← IsScalarTower.algebraMap_apply R S T,
    ← LinearMap.smul_apply, ← map_smul, he, map_zero, LinearMap.zero_apply, zero_smul]

/-- If a solution becomes surjective on a faithfully flat cover, the
Fitting condition already holds downstairs. The solution itself need
only be defined over the cover. -/
theorem fittingIdeal_le_ker_of_surjective_baseChange₂_apply_of_faithfullyFlat
    {V W : Type*} [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    [Module.FaithfullyFlat S T] [FaithfulSMul S (S ⊗[R] W)]
    (b : M →ₗ[R] V →ₗ[R] W) {x : T ⊗[R] M} (hx : x ∈ ker (d.baseChange T))
    (h : Surjective (b.baseChange₂ T x)) :
    fittingIdeal R C 0 ≤ RingHom.ker (algebraMap R S) := by
  let e := AlgebraTensorModule.cancelBaseChange R S T T W
  have : FaithfulSMul S (T ⊗[S] (S ⊗[R] W)) := FaithfulSMul.of_injective _
    (Module.FaithfullyFlat.tensorProduct_mk_injective (A := S) (B := T) (S ⊗[R] W))
  have : FaithfulSMul S (T ⊗[R] W) :=
    FaithfulSMul.of_injective (e.restrictScalars S) e.injective
  exact d.fittingIdeal_le_ker_of_surjective_apply S T (b.baseChange₂ T) hx h

end LinearMap

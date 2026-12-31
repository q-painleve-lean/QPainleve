/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LocalProperties.Fiber.Scalars
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Basic
import QPainleve.LinearAlgebra.TensorProduct.Kernel.Dimension
import TauCeti.Algebra.Module.Submodule.Map

/-! # Scalar actions from the geometric kernel bound

The identity operator detects a nonvanishing solution on every closed fibre.
No finiteness or flatness is required of the module acted on.
-/

public section

open scoped TensorProduct
open Module

namespace LinearMap

variable {R M N W : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommMonoid W] [Module R W]
    {d : M →ₗ[R] N} {b : M →ₗ[R] W →ₗ[R] W}

local notation "K" I:arg => AlgebraicClosure (Ideal.ResidueField I)

variable [Module.Finite R M] [Module.Flat R N]
    (hd : ∀ (I : Ideal R) [I.IsMaximal], finrank (K I) (ker (d.baseChange (K I))) ≤ 1)
    (hw : ∀ (I : Ideal R) [I.IsMaximal],
      FaithfulSMul I.ResidueField (I.ResidueField ⊗[R] W))
    (hb : LinearMap.id ∈ (ker d).map b)

include hd hw hb

/-- If the identity is the action of a solution and geometric kernels on
closed fibres have dimension at most one, the actions of solutions after
arbitrary scalar extension are exactly the scalar operators. -/
theorem map_ker_baseChange₂_eq_span_id (S : Type*) [CommRing S] [Algebra R S] :
    (ker (d.baseChange S)).map (b.baseChange₂ S) = Submodule.span S {LinearMap.id} := by
  obtain ⟨e, he, he'⟩ := hb
  have hn (I : Ideal R) [I.IsMaximal] : (1 : I.ResidueField) ⊗ₜ[R] e ≠ 0 := by
    have := hw I
    intro hz
    have h := congrArg (b.baseChange₂ I.ResidueField) hz
    rw [baseChange₂_tmul, one_smul, he', baseChange_id, map_zero] at h
    apply one_ne_zero (α := I.ResidueField)
    exact FaithfulSMul.eq_of_smul_eq_smul fun x : I.ResidueField ⊗[R] W ↦ by
      rw [one_smul, zero_smul]
      exact LinearMap.congr_fun h x
  rw [ker_baseChange_eq_span_singleton_of_finrank_le_one (mem_ker.mp he) hn
    (fun I _ ↦ by rw [← d.finrank_ker_baseChange_eq_of_tower I.ResidueField (K I)]; exact hd I),
    Submodule.map_span_singleton, baseChange₂_tmul, one_smul, he', baseChange_id]

/-- Over the original ring the solution operators are the scalar operators. -/
theorem map_ker_eq_span_id : (ker d).map b = Submodule.span R {LinearMap.id} := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr hb)
  rintro _ ⟨x, hx, rfl⟩
  have ht := Submodule.mem_map_of_mem (f := b.baseChange₂ R) (p := ker (d.baseChange R))
    (r := (1 : R) ⊗ₜ[R] x)
    (mem_ker.mpr (by rw [baseChange_tmul, mem_ker.mp hx, TensorProduct.tmul_zero]))
  rw [map_ker_baseChange₂_eq_span_id hd hw hb, Submodule.mem_span_singleton,
    baseChange₂_tmul, one_smul] at ht
  obtain ⟨r, hr⟩ := ht
  refine Submodule.mem_span_singleton.mpr ⟨r, LinearMap.ext fun w ↦ ?_⟩
  have h := congrArg (TensorProduct.lid R W) (LinearMap.congr_fun hr ((1 : R) ⊗ₜ[R] w))
  simpa only [LinearMap.smul_apply, id_apply, map_smul, baseChange_tmul, TensorProduct.lid_tmul,
    one_smul] using h

end LinearMap

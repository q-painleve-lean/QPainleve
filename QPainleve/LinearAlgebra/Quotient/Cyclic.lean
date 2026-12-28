/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import QPainleve.RingTheory.Ideal.FinsetGCD
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Cyclic quotients detected by an integral functional -/

public noncomputable section

open Submodule

variable {I : Type*} [Fintype I]

namespace LinearMap

variable {N : Type*} [AddCommGroup N] (f : N →ₗ[ℤ] ℤ) (v : I → N)

local notation "L" => Fintype.linearCombination ℤ v
local notation "g" => Finset.univ.gcd (f ∘ v)

/-- Membership in the span is detected by one divisibility when the kernel
of an integral functional lies in that span. -/
theorem mem_range_linearCombination_iff_dvd
    (hk : f.ker ≤ (L).range) (x : N) : x ∈ (L).range ↔ g ∣ f x := by
  have he : (L).range.map f = Ideal.span {g} := by
    rw [Fintype.range_linearCombination, map_span, ← Set.range_comp]
    exact Ideal.span_range_eq_span_gcd _
  rw [← Submodule.comap_map_eq_self hk, he, Submodule.mem_comap,
    Ideal.mem_span_singleton]

variable (hf : Function.Surjective f) (hk : f.ker ≤ (Fintype.linearCombination ℤ v).range)

/-- Reduction of a primitive integral functional modulo the gcd of its
values identifies the quotient. Modulus zero gives an infinite cyclic group. -/
def quotientEquivZModOfKerLE :
    (N ⧸ (L).range) ≃ₗ[ℤ] ZMod (g).natAbs := by
  let c := (Int.castRingHom (ZMod (g).natAbs)).toAddMonoidHom.toIntLinearMap
  have hc : Function.Surjective c := ZMod.intCast_surjective
  have he : (L).range = (c.comp f).ker := by
    ext x
    rw [mem_range_linearCombination_iff_dvd f v hk, LinearMap.mem_ker]
    change g ∣ f x ↔ ((f x : ℤ) : ZMod (g).natAbs) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd]
  exact (Submodule.quotEquivOfEq _ _ he).trans
    ((c.comp f).quotKerEquivOfSurjective (hc.comp hf))

@[simp] theorem quotientEquivZModOfKerLE_mk (x : N) :
    quotientEquivZModOfKerLE f v hf hk (Submodule.Quotient.mk x) = (f x : ZMod (g).natAbs) := by
  simp only [quotientEquivZModOfKerLE, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

/-- The inverse sends a reduced functional value to the class of its argument. -/
@[simp] theorem quotientEquivZModOfKerLE_symm_intCast (x : N) :
    (quotientEquivZModOfKerLE f v hf hk).symm (f x : ZMod (g).natAbs) =
      Submodule.Quotient.mk x := by
  rw [LinearEquiv.symm_apply_eq, quotientEquivZModOfKerLE_mk]

end LinearMap

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.Ideal.Dual
public import Mathlib.RingTheory.Ideal.Colon

/-!
# Dual of an ideal containing a regular element

Evaluation at a regular element `a ∈ I` identifies the module dual of
`I` with the colon ideal `(a) : I`, including over rings with zero divisors.
-/

public noncomputable section

namespace Ideal

variable {R : Type*} [CommSemiring R] {I : Ideal R} (a : I)

/-- Evaluation at an ideal element, with the codomain restricted to the colon. -/
def dualToColon : Module.Dual R I →ₗ[R] (span {(a : R)}).colon I where
  toFun l := ⟨l a, Submodule.mem_colon.mpr fun x hx ↦
    mem_span_singleton.mpr ⟨l ⟨x, hx⟩, by
      simpa only [smul_eq_mul, mul_comm x] using
        (I.smul_linearMap_apply l a.property ⟨x, hx⟩).symm⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem dualToColon_apply (l : Module.Dual R I) :
    (dualToColon a l : R) = l a := by rfl

variable (ha : IsLeftRegular (a : R))

include ha in
/-- Each numerator in the colon determines exactly one functional. -/
theorem bijective_dualToColon : Function.Bijective (dualToColon a) := by
  constructor
  · intro l m h
    have H := congrArg Subtype.val h
    rw [dualToColon_apply, dualToColon_apply] at H
    exact I.linearMap_ext_of_isSMulRegular a.property ha.isSMulRegular H
  · intro b
    have hr (x : I) : (b.val • I.subtype) x ∈ LinearMap.range (LinearMap.mul R R (a : R)) := by
      rw [Ideal.range_mul']
      exact Submodule.mem_colon.mp b.property x.val x.property
    refine ⟨LinearMap.codRestrictOfInjective _ _ ha hr, Subtype.ext ?_⟩
    rw [dualToColon_apply]
    apply ha
    exact (LinearMap.codRestrictOfInjective_comp_apply _ _ ha hr a).trans (mul_comm _ _)

/-- Identify the dual of an ideal with a colon by choosing a regular denominator. -/
def dualEquivColon (ha : IsLeftRegular (a : R)) :
    Module.Dual R I ≃ₗ[R] (span {(a : R)}).colon I :=
  LinearEquiv.ofBijective (dualToColon a) (bijective_dualToColon a ha)

@[simp] theorem dualEquivColon_apply (l : Module.Dual R I) :
    (dualEquivColon a ha l : R) = l a := by rfl

/-- The inverse sends a numerator `b` to division of `b * x` by `a` on the ideal. -/
theorem mul_dualEquivColon_symm_apply (b : (span {(a : R)}).colon I) (x : I) :
    (a : R) * (dualEquivColon a ha).symm b x = (b : R) * (x : R) := by
  have h := I.smul_linearMap_apply ((dualEquivColon a ha).symm b) a.property x
  rw [smul_eq_mul, smul_eq_mul, ← dualEquivColon_apply a ha, LinearEquiv.apply_symm_apply] at h
  exact h.trans (mul_comm _ _)

end Ideal

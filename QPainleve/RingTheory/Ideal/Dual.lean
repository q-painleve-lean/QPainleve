/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Ideal.Colon

/-!
# Dual of an ideal containing a regular element

Evaluation at a regular element `a ∈ I` identifies the module dual of
`I` with the colon ideal `(a) : I`, including over rings with zero divisors.
-/

public noncomputable section

namespace Ideal

variable {R : Type*} [CommSemiring R] {I : Ideal R} (a : I)

/-- A functional on an ideal acts like multiplication by the fraction with
numerator its value at `a` and denominator `a`. -/
theorem mul_dual_apply (l : Module.Dual R I) (x : I) :
    (a : R) * l x = l a * (x : R) := by
  rw [mul_comm (l a), ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul]
  exact congrArg l (Subtype.ext (mul_comm _ _))

/-- Evaluation at an ideal element, with the codomain restricted to the colon. -/
def dualToColon : Module.Dual R I →ₗ[R] (span {(a : R)}).colon I where
  toFun l := ⟨l a, Submodule.mem_colon.mpr fun x hx ↦
    mem_span_singleton.mpr ⟨l ⟨x, hx⟩, (mul_dual_apply a l ⟨x, hx⟩).symm⟩⟩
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
    ext x
    apply ha
    dsimp only
    rw [mul_dual_apply, mul_dual_apply, H]
  · intro b
    have hd (x : I) : ∃ t : R, (a : R) * t = b.val * x.val := by
      exact (mem_span_singleton.mp (Submodule.mem_colon.mp b.property x.val x.property)).imp
        (fun _ h ↦ h.symm)
    choose g hg using hd
    let l : Module.Dual R I :=
      { toFun := g
        map_add' x y := by
          apply ha
          dsimp only
          rw [mul_add, hg, hg, hg, Submodule.coe_add, mul_add]
        map_smul' r x := by
          apply ha
          dsimp only
          rw [RingHom.id_apply, smul_eq_mul, mul_left_comm (a : R), hg, hg,
            Submodule.coe_smul_of_tower, smul_eq_mul, mul_left_comm] }
    refine ⟨l, Subtype.ext ?_⟩
    rw [dualToColon_apply]
    exact ha ((hg a).trans (mul_comm _ _))

/-- Identify the dual of an ideal with a colon by choosing a regular denominator. -/
def dualEquivColon (ha : IsLeftRegular (a : R)) :
    Module.Dual R I ≃ₗ[R] (span {(a : R)}).colon I :=
  LinearEquiv.ofBijective (dualToColon a) (bijective_dualToColon a ha)

@[simp] theorem dualEquivColon_apply (l : Module.Dual R I) :
    (dualEquivColon a ha l : R) = l a := by rfl

/-- The inverse sends a numerator `b` to division of `b * x` by `a` on the ideal. -/
theorem mul_dualEquivColon_symm_apply (b : (span {(a : R)}).colon I) (x : I) :
    (a : R) * (dualEquivColon a ha).symm b x = (b : R) * (x : R) := by
  rw [mul_dual_apply, ← dualEquivColon_apply a ha, LinearEquiv.apply_symm_apply]

end Ideal

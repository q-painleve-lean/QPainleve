/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Exact

/-!
# Successive layers of a two-sided principal left ideal

Let `I = A a` be two-sided in a possibly noncommutative ring. Right
multiplication by `a ^ n` maps `A / I` onto the kernel of reduction from
`A / I ^ (n + 1)` to `A / I ^ n`. Right regularity makes this a copy of
`A / I` as a left module.
-/

public noncomputable section

namespace Ideal

open LinearMap

/-- The range of an iterated right multiplication is the corresponding
ideal power, viewed over the chosen ring of scalars. -/
theorem range_pow_mulRight (R : Type*) [Semiring R] {A : Type*} [Semiring A]
    [Module R A] [IsScalarTower R A A] (a : A) [(span {a}).IsTwoSided] (n : ℕ) :
    range (mulRight R a ^ n) = (span {a} ^ n).restrictScalars R := by
  rw [pow_mulRight, span_singleton_pow]
  exact congrArg (Submodule.restrictScalars R) (LinearMap.range_toSpanSingleton (R := A) (a ^ n))

variable {A : Type*} [Ring A] (a : A) [(span {a}).IsTwoSided] (n : ℕ)

local notation "I" => Ideal.span (singleton a)

private theorem range_mulRight_comp :
    range ((mulRight A a ^ n) ∘ₗ mulRight A a) = I ^ (n + 1) := by
  rw [← Module.End.mul_eq_comp, ← pow_succ]
  exact range_pow_mulRight A a (n + 1)

/-- Map the first quotient to the last layer by right multiplication. -/
def principalLayer : A ⧸ I →ₗ[A] A ⧸ (I ^ (n + 1)) :=
  (Submodule.quotEquivOfEq _ _ (range_mulRight_comp a n)).toLinearMap ∘ₗ
    (mulRight A a).cokerToCokerComp (mulRight A a ^ n) ∘ₗ
    (Submodule.quotEquivOfEq _ _
      (show range (mulRight A a) = I from range_toSpanSingleton a).symm).toLinearMap

@[simp] theorem principalLayer_mk (b : A) :
    principalLayer a n (Quotient.mk I b) = Quotient.mk (I ^ (n + 1)) (b * a ^ n) := by
  change principalLayer a n (Submodule.Quotient.mk b) = Submodule.Quotient.mk _
  simp only [principalLayer, comp_apply, LinearEquiv.coe_toLinearMap,
    Submodule.quotEquivOfEq_mk, cokerToCokerComp_mk, pow_mulRight, mulRight_apply]

/-- No additional relation appears in a layer if the generator is right regular. -/
theorem principalLayer_injective (ha : IsRightRegular a) :
    Function.Injective (principalLayer a n) :=
  (Submodule.quotEquivOfEq _ _ (range_mulRight_comp a n)).injective.comp
    (((mulRight A a).cokerToCokerComp_injective (mulRight A a ^ n)
      (by rw [pow_mulRight]; exact ha.pow n)).comp
      (Submodule.quotEquivOfEq _ _
        (show range (mulRight A a) = I from range_toSpanSingleton a).symm).injective)

/-- Exactness at the higher quotient holds without regularity. -/
theorem exact_principalLayer_factor :
    Function.Exact (principalLayer a n)
      (Submodule.factor (pow_le_pow_right («I» := I) (Nat.le_succ n))) := by
  refine Function.Exact.of_ladder_linearEquiv_of_exact
    (e₁ := Submodule.quotEquivOfEq _ _
      (show range (mulRight A a) = I from range_toSpanSingleton a))
    (e₂ := Submodule.quotEquivOfEq _ _ (range_mulRight_comp a n))
    (e₃ := Submodule.quotEquivOfEq _ _ (range_pow_mulRight A a n))
    ?_ ?_ ((mulRight A a).exact_cokerToCokerComp_factor (mulRight A a ^ n))
  · ext
    rfl
  · ext
    rfl

end Ideal

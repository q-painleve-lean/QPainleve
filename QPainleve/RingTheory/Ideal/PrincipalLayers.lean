/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import TauCeti.LinearAlgebra.Quotient.SpanSingleton
import TauCeti.LinearAlgebra.Quotient.Basic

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

/-- Map the first quotient to the last layer by right multiplication. -/
def principalLayer : A ⧸ I →ₗ[A] A ⧸ (I ^ (n + 1)) :=
  (Submodule.quotEquivOfEq _ _
    (show Submodule.span A {a * a ^ n} = I ^ (n + 1) by
      rw [span_singleton_pow, pow_succ'])).toLinearMap ∘ₗ
    Submodule.quotSpanSingletonMulRight a (a ^ n)

@[simp] theorem principalLayer_mk (b : A) :
    principalLayer a n (Quotient.mk I b) = Quotient.mk (I ^ (n + 1)) (b * a ^ n) := by
  change principalLayer a n (Submodule.Quotient.mk b) = Submodule.Quotient.mk _
  rw [principalLayer, comp_apply, LinearEquiv.coe_toLinearMap,
    Submodule.quotSpanSingletonMulRight_mk, Submodule.quotEquivOfEq_mk]

/-- No additional relation appears in a layer if the generator is right regular. -/
theorem principalLayer_injective (ha : IsRightRegular a) :
    Function.Injective (principalLayer a n) := by
  rw [principalLayer, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  refine Function.Injective.comp (LinearEquiv.injective _) ?_
  have h (b : A) : (Submodule.span A {a * a ^ n}).mkQ (b * a ^ n) =
      Submodule.quotSpanSingletonMulRight a (a ^ n) ((I).mkQ b) :=
    (Submodule.quotSpanSingletonMulRight_mk _ _ _).symm
  have he := Submodule.mapQ_eq_of_mkQ_apply_eq (f := mulRight A (a ^ n)) h
  rw [← he (Submodule.le_comap_of_mkQ_apply_eq (f := mulRight A (a ^ n)) h),
    Submodule.mapQ_injective_iff]
  intro b hb
  obtain ⟨c, hc⟩ := mem_span_singleton'.mp hb
  exact mem_span_singleton'.mpr ⟨c, ha.pow n ((mul_assoc c a (a ^ n)).trans hc)⟩

/-- Exactness at the higher quotient holds without regularity. -/
theorem exact_principalLayer_factor :
    Function.Exact (principalLayer a n)
      (Submodule.factor (pow_le_pow_right («I» := I) (Nat.le_succ n))) := by
  refine Function.Exact.of_ladder_linearEquiv_of_exact
    (e₁ := LinearEquiv.refl A (A ⧸ I))
    (e₂ := Submodule.quotEquivOfEq _ _
      (show Submodule.span A {a * a ^ n} = I ^ (n + 1) by
        rw [span_singleton_pow, pow_succ']))
    (e₃ := Submodule.quotEquivOfEq _ _
      (show Submodule.span A {a ^ n} = I ^ n from (span_singleton_pow a n).symm))
    ?_ ?_ (Submodule.exact_quotSpanSingletonMulRight_factor a (a ^ n))
  · ext
    rfl
  · ext
    rfl

end Ideal

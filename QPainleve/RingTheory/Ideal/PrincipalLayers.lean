/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Exact.Basic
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
  ext x
  rw [pow_mulRight, span_singleton_pow, Submodule.restrictScalars_mem,
    mem_span_singleton', mem_range]
  rfl

variable {A : Type*} [Ring A] (a : A) [(span {a}).IsTwoSided] (n : ℕ)

local notation "I" => Ideal.span (singleton a)

/-- Map the first quotient to the last layer by right multiplication. -/
def principalLayer : A ⧸ I →ₗ[A] A ⧸ (I ^ (n + 1)) :=
  Submodule.mapQ I _ (LinearMap.mulRight A (a ^ n)) (by
    intro b hb
    obtain ⟨c, rfl⟩ := mem_span_singleton'.mp hb
    rw [Submodule.mem_comap, LinearMap.mulRight_apply, span_singleton_pow,
      mem_span_singleton', pow_succ', mul_assoc]
    exact ⟨c, rfl⟩)

@[simp] theorem principalLayer_mk (b : A) :
    principalLayer a n (Quotient.mk I b) = Quotient.mk (I ^ (n + 1)) (b * a ^ n) := by rfl

/-- No additional relation appears in a layer if the generator is right regular. -/
theorem principalLayer_injective (ha : IsRightRegular a) :
    Function.Injective (principalLayer a n) := by
  rw [principalLayer, Submodule.mapQ_injective_iff]
  intro c hc
  rw [Submodule.mem_comap, mulRight_apply, span_singleton_pow, mem_span_singleton',
    pow_succ'] at hc
  obtain ⟨d, hd⟩ := hc
  exact mem_span_singleton'.mpr ⟨d, ha.pow n ((mul_assoc d a (a ^ n)).trans hd)⟩

/-- Exactness at the higher quotient holds without regularity. -/
theorem exact_principalLayer_factor :
    Function.Exact (principalLayer a n)
      (Submodule.factor (pow_le_pow_right («I» := I) (Nat.le_succ n))) := by
  rw [LinearMap.exact_iff, principalLayer, Submodule.range_mapQ, Submodule.factor,
    Submodule.ker_mapQ, Submodule.comap_id, ← pow_mulRight, range_pow_mulRight]
  rfl

end Ideal

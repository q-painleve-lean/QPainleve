/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Oriented.Basic
public import TauCeti.Algebra.Module.Submodule.Saturation
public import Mathlib.Algebra.Polynomial.Laurent
import QPainleve.Algebra.QuantumTorus.Laurent.Basic
import QPainleve.Algebra.MonoidAlgebra.Twisted.Invariant

/-! # Saturation of invariant submodules along a character -/

public noncomputable section

open scoped nonZeroDivisors
open Module Multiplicative TauCeti TwistedMonoidAlgebra Submodule LaurentPolynomial

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {K M : Type*} [CommSemiring K] {q : Kˣ}
    [AddCommMonoid M] [Module K M] {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    {x : Dual ℤ N} [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M]
    (hx : Algebra.lsmul K K M (T 1 : K[T;T⁻¹]) = a (of (ofAdd x)))

/-- Any two characters act as an operator pair. Their commutation parameter
is determined by their skew pairing, even when they do not form a basis. -/
def characterOperators {A : Type*} [Semiring A] [Algebra K A]
    (ρ : OrientedTorus o h q →ₐ[K] A) (x m : Dual ℤ N) :
    Operators (q ^ dualSkew o h m x) A where
  X := ((TwistedMonoidAlgebra.isUnit_of (α := orientedFactor o h q) (ofAdd x)).map ρ).unit
  F := ((TwistedMonoidAlgebra.isUnit_of (α := orientedFactor o h q) (ofAdd m)).map ρ).unit
  relation := by
    apply Units.ext
    have e := congrArg ρ (oriented_comm o h q m x)
    rw [map_mul, map_smul, map_mul, Algebra.smul_def, ← mul_assoc] at e
    exact e

@[simp] theorem characterOperators_X {A : Type*} [Semiring A] [Algebra K A]
    (ρ : OrientedTorus o h q →ₐ[K] A) (x m : Dual ℤ N) :
    ((characterOperators ρ x m).X : A) = ρ (of (ofAdd x)) := (rfl)

@[simp] theorem characterOperators_F {A : Type*} [Semiring A] [Algebra K A]
    (ρ : OrientedTorus o h q →ₐ[K] A) (x m : Dual ℤ N) :
    ((characterOperators ρ x m).F : A) = ρ (of (ofAdd m)) := (rfl)

include hx in
/-- A Laurent submodule preserved by the quantum torus stays invariant
after saturation by non-zero-divisors. Each character acts semilinearly
through a rescaling of the Laurent variable, which preserves denominators. -/
theorem forall_mem_invtSubmodule_saturation (U : Submodule K[T;T⁻¹] M)
    (hs : ∀ l, U.restrictScalars K ∈ (a l).invtSubmodule) :
    ∀ l, ((saturation K[T;T⁻¹]⁰ U).restrictScalars K) ∈ (a l).invtSubmodule := by
  apply forall_mem_invtSubmodule_iff_of.mpr
  intro m
  rw [End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro z hz
  let p := characterOperators a x m.toAdd
  let e := rescaleEquiv (q ^ dualSkew o h m.toAdd x)
  have hx' : Algebra.lsmul K K M (T 1 : K[T;T⁻¹]) = p.X.val := hx
  change p.F.val z ∈ saturation K[T;T⁻¹]⁰ U
  rw [← Operators.laurentShift_apply p hx']
  refine map_mem_saturation_of_dvd (P := U) (P₂ := U) (M := K[T;T⁻¹]⁰)
    (M₂ := K[T;T⁻¹]⁰) (p.laurentShift hx') ?_ ?_ hz
  · simp only [Operators.laurentShift_apply]
    exact (End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp (hs (of m))
  · intro r hr
    refine ⟨e r, ?_, dvd_refl _⟩
    rw [← MulEquivClass.map_nonZeroDivisors e]
    exact Submonoid.mem_map_of_mem e hr

end QPainleve.IntegralTorus

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Oriented.Invariant
public import TauCeti.Algebra.Module.Submodule.Saturation
public import Mathlib.Algebra.Polynomial.Laurent
import QPainleve.Algebra.Polynomial.Laurent.Submodule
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
  have hx' : Algebra.lsmul K K M (T 1 : K[T;T⁻¹]) = p.X.val := by
    rw [show p.X.val = _ from characterOperators_X a x m.toAdd, hx]
  have hF : p.F.val = a (of m) := characterOperators_F a x m.toAdd
  rw [← hF]
  change p.F.val z ∈ saturation K[T;T⁻¹]⁰ U
  rw [← Operators.laurentShift_apply p hx']
  refine map_mem_saturation_of_dvd (P := U) (P₂ := U) (M := K[T;T⁻¹]⁰)
    (M₂ := K[T;T⁻¹]⁰) (p.laurentShift hx') ?_ ?_ hz
  · simp only [Operators.laurentShift_apply, hF]
    exact (End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp (hs (of m))
  · intro r hr
    refine ⟨e r, ?_, dvd_refl _⟩
    rw [← MulEquivClass.map_nonZeroDivisors e]
    exact Submonoid.mem_map_of_mem e hr

/-- View an invariant coefficient submodule as a Laurent submodule
with the chosen character acting as the variable. -/
def invariantLaurent (S : InvariantSubmodule a) : Submodule K[T;T⁻¹] M :=
  laurentOfMapEq (by
    rw [hx]
    exact map_character_eq_of_forall_mem_invtSubmodule S.property x)

@[simp] theorem restrictScalars_invariantLaurent (S : InvariantSubmodule a) :
    (invariantLaurent hx S).restrictScalars K = S.val :=
  restrictScalars_laurentOfMapEq _

@[simp] theorem coe_invariantLaurent (S : InvariantSubmodule a) :
    (invariantLaurent hx S : Set M) = S.val :=
  coe_laurentOfMapEq _

@[simp] theorem mem_invariantLaurent (S : InvariantSubmodule a) {z : M} :
    z ∈ invariantLaurent hx S ↔ z ∈ S.val := mem_laurentOfMapEq _

local notation "C" => saturation K[T;T⁻¹]⁰

/-- Close an invariant coefficient submodule under cancellation of
regular Laurent polynomials in the chosen character. -/
def invariantSaturation : ClosureOperator (InvariantSubmodule a) :=
  ClosureOperator.mk₂
    (fun S ↦ ⟨((C) (invariantLaurent hx S)).restrictScalars K,
      forall_mem_invtSubmodule_saturation hx _ (by
        rw [restrictScalars_invariantLaurent]
        exact S.property)⟩)
    (fun S z hz ↦ mem_saturation_of_mem ((mem_invariantLaurent hx S).mpr hz))
    (fun S U h ↦ (C).le_closure_iff.mp
      (show invariantLaurent hx S ≤ (C) (invariantLaurent hx U) from
        fun z hz ↦ h ((mem_invariantLaurent hx S).mp hz)))

@[simp] theorem coe_invariantSaturation (S : InvariantSubmodule a) :
    (invariantSaturation hx S).val =
      ((C) (invariantLaurent hx S)).restrictScalars K := (rfl)

/-- Lifting the invariant closure to Laurent scalars gives ordinary saturation. -/
@[simp] theorem invariantLaurent_invariantSaturation (S : InvariantSubmodule a) :
    invariantLaurent hx (invariantSaturation hx S) = (C) (invariantLaurent hx S) := by
  apply restrictScalars_injective K
  rw [restrictScalars_invariantLaurent, coe_invariantSaturation]

/-- Membership in the closure amounts to clearing a single denominator. -/
theorem mem_invariantSaturation_iff (S : InvariantSubmodule a) {z : M} :
    z ∈ (invariantSaturation hx S).val ↔ ∃ r ∈ K[T;T⁻¹]⁰, r • z ∈ S.val := by
  rw [coe_invariantSaturation]
  change z ∈ (C) (invariantLaurent hx S) ↔ _
  simp only [mem_saturation_iff, mem_invariantLaurent]

/-- A submodule is closed precisely when every regular Laurent
polynomial reflects membership. -/
@[simp] theorem isClosed_invariantSaturation_iff (S : InvariantSubmodule a) :
    (invariantSaturation hx).IsClosed S ↔
      ∀ r ∈ K[T;T⁻¹]⁰, ∀ z, r • z ∈ S.val → z ∈ S.val := by
  rw [ClosureOperator.isClosed_iff_closure_le]
  change (invariantSaturation hx S).val ≤ S.val ↔ _
  rw [coe_invariantSaturation, ← restrictScalars_invariantLaurent hx S,
    restrictScalars_le, ← ClosureOperator.isClosed_iff_closure_le, isClosed_saturation_iff]
  rfl

end QPainleve.IntegralTorus

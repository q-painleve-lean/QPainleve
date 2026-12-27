/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Pure.Basic

/-!
# Pure structure maps with noncommutative target

The structure map remains pure after scalar extension. Reducing at a maximal
ideal detects any scalar which could not have been a unit.
-/

public section

open scoped TensorProduct

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]

/-- Purity of the structure map survives arbitrary commutative base change. -/
theorem LinearMap.IsPure.algebraMap_tensorProduct (hp : (Algebra.linearMap R A).IsPure)
    (S : Type*) [CommRing S] [Algebra R S] :
    (Algebra.linearMap S (S ⊗[R] A)).IsPure := by
  convert! (hp.baseChange S).comp (Algebra.TensorProduct.rid R S S).symm.toLinearEquiv.isPure
    using 1
  ext
  simp

/-- A pure structure map reflects units even for noncommutative algebras. -/
theorem LinearMap.IsPure.isLocalHom_algebraMap (hp : (Algebra.linearMap R A).IsPure) :
    IsLocalHom (algebraMap R A) where
  map_nonunit r h := by
    by_contra hr
    obtain ⟨I, hI, hi⟩ := Ideal.exists_le_maximal (Ideal.span {r})
      (mt Ideal.span_singleton_eq_top.mp hr)
    have hzero : algebraMap R (R ⧸ I) r = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hi (Ideal.subset_span (Set.mem_singleton r)))
    have hinj := (hp.algebraMap_tensorProduct (R ⧸ I)).injective
    have := Function.Injective.nontrivial hinj
    have hy := h.map (Algebra.TensorProduct.includeRight (R := R) (A := R ⧸ I) (B := A))
    rw [Algebra.TensorProduct.includeRight_apply,
      ← mul_one (algebraMap R A r), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
      Algebra.smul_def, hzero, zero_mul, TensorProduct.zero_tmul] at hy
    exact not_isUnit_zero hy

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import QPainleve.Algebra.Polynomial.Splits.Regular

/-! # Flatness on a geometric affine line -/

public section

open Polynomial TensorProduct

variable {K A M : Type*}

variable [Field K] [AddCommGroup M]

/-- Over an algebraically closed field, a module on the affine line is
flat exactly when multiplication by each linear factor is injective.
The coordinate ring may be given by a polynomial presentation. -/
theorem Module.flat_iff_isSMulRegular_of_equiv_polynomial [IsAlgClosed K]
    [CommRing A] [Module A M] (e : K[X] ≃+* A) :
    Module.Flat A M ↔ ∀ c : K, IsSMulRegular M (e (X - C c)) := by
  have : IsDomain A := e.symm.injective.isDomain _
  have : IsPrincipalIdealRing A := .of_surjective e e.surjective
  constructor
  · intro h c
    exact .of_ne_zero ((map_ne_zero_iff e e.injective).mpr (X_sub_C_ne_zero c))
  · intro h
    rw [Flat.flat_iff_torsion_eq_bot_of_isBezout, ← Submodule.isTorsionFree_iff_torsion_eq_bot,
      Module.isTorsionFree_iff_smul_eq_zero]
    intro a x hx
    obtain ⟨p, rfl⟩ := e.surjective a
    by_cases hn : p = 0
    · exact .inl (by simp [hn])
    have hu := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn))
    have hi := ((IsAlgClosed.splits p).isSMulRegular_iff e.toMonoidHom
      ((hu.map e.toMonoidHom).isSMulRegular M)).mpr (fun c _ ↦ h c)
    exact .inr (hi (hx.trans (smul_zero _).symm))

/-- Flatness on the scalar extension of an affine line can be checked
on the differences between its coordinate and each geometric scalar. -/
theorem Module.flat_polynomial_tensor_iff {R : Type*} [CommRing R] [Algebra R K]
    [IsAlgClosed K] [Module (R[X] ⊗[R] K) M] :
    Module.Flat (R[X] ⊗[R] K) M ↔ ∀ c : K,
      IsSMulRegular M ((X : R[X]) ⊗ₜ[R] (1 : K) - (1 : R[X]) ⊗ₜ[R] c) := by
  let e := (polyEquivTensor R K).trans (Algebra.TensorProduct.comm R K R[X])
  rw [flat_iff_isSMulRegular_of_equiv_polynomial e.toRingEquiv]
  simp [e]

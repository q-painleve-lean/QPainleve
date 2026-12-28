/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.IntegralTwist
import QPainleve.Algebra.MonoidAlgebra.Twisted.Intertwiner
import TauCeti.Algebra.Group.Action.Pow

/-! # Intertwiners of integral quantum torus actions -/

public section

open Module TauCeti

namespace QPainleve.IntegralTorus.Operators

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {q : Rˣ}
    (p : Operators q (Module.End R M)) (r : Operators q (Module.End R N))

/-- Commutation with the two operators tests equivariance for the entire torus. -/
theorem semiconj_lift_iff (e : M →ₗ[R] N) :
    (∀ z, Function.Semiconj e (p.lift z) (r.lift z)) ↔
      (∀ x, e (p.X • x) = r.X • e x) ∧ (∀ x, e (p.F • x) = r.F • e x) := by
  constructor
  · intro h
    constructor
    · intro x
      change e (p.X.val x) = r.X.val (e x)
      rw [← operators_lift p, ← operators_lift r, operators_X, operators_X,
        LinearMap.smul_apply, LinearMap.smul_apply, map_smul, h _ x]
    · intro x
      change e (p.F.val x) = r.F.val (e x)
      rw [← operators_lift p, ← operators_lift r, operators_F, operators_F, h _ x]
  · rintro ⟨hx, hf⟩
    apply (TwistedMonoidAlgebra.semiconj_iff_of _ _ e).mpr
    intro m x
    suffices h : e (p.lift (Z q m.toAdd) x) = r.lift (Z q m.toAdd) (e x) by
      simpa only [Z_def, ofAdd_toAdd] using h
    rw [lift_Z, lift_Z, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    congr 1
    change e ((p.X ^ m.toAdd.1 * p.F ^ m.toAdd.2) • x) =
      (r.X ^ m.toAdd.1 * r.F ^ m.toAdd.2) • e x
    rw [mul_smul, mul_smul, apply_zpow_smul hx, apply_zpow_smul hf]

/-- Moving X to the left of the j-th translate of a vector. -/
theorem F_zpow_X (j : ℤ) (x : M) :
    p.F ^ j • p.X • x = (↑(q ^ j) : R) • p.X • p.F ^ j • x := by
  have h := p.zpow_comm j 1
  rw [zpow_one, mul_one] at h
  rw [← mul_smul, h, mul_smul, mul_smul]
  rfl

/-- Moving X to the right of the j-th translate of a vector. -/
theorem X_F_zpow (j : ℤ) (x : M) :
    p.X • p.F ^ j • x = (↑(q ^ (-j)) : R) • p.F ^ j • p.X • x := by
  rw [F_zpow_X, ← mul_smul (↑(q ^ (-j)) : R), ← Units.val_mul, zpow_neg,
    inv_mul_cancel, Units.val_one, one_smul]

end QPainleve.IntegralTorus.Operators

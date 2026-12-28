/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.IntegralTwist
public import QPainleve.Algebra.Module.Submodule.Pointwise

/-! # The action of an integral torus operator pair on vectors and submodules -/

public section

open scoped Pointwise

namespace QPainleve.IntegralTorus

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    {q : Rˣ} (p : Operators q A)

/-- The two operators commute on the lattice of submodules, including for
negative powers. -/
theorem Operators.zpow_smul_comm (i j : ℤ) (L : Submodule R M) :
    p.F ^ i • p.X ^ j • L = p.X ^ j • p.F ^ i • L := by
  rw [← mul_smul, p.zpow_comm, mul_smul, mul_smul, Submodule.units_map_algebraMap_smul]

namespace Operators

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {q : Rˣ} (p : Operators q (Module.End R M))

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

/-- Each translate is an eigenvector at the corresponding weight. -/
theorem X_translate {p : Operators q (Module.End R M)} {a : Rˣ} {v : M}
    (hv : p.X • v = (a : R) • v) (j : ℤ) :
    p.X • p.F ^ j • v = (↑(q ^ (-j) * a) : R) • p.F ^ j • v := by
  rw [p.X_F_zpow, hv, Units.smul_def (p.F ^ j), Module.End.smul_def, map_smul,
    Units.val_mul, mul_smul]
  rfl

end Operators

end QPainleve.IntegralTorus

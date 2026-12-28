/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.IntegralTwist
public import QPainleve.Algebra.Module.Submodule.Pointwise

/-! # The action of an integral torus operator pair on submodules -/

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

end QPainleve.IntegralTorus

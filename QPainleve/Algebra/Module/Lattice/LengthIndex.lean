/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import TauCeti.Algebra.Module.Lattice.LengthIndex

/-!
# The signed length index under a common linear transport
-/

public section

open scoped Pointwise

namespace Submodule

variable {R M G : Type*} [Ring R] [AddCommGroup M] [Module R M] [Group G]
    [DistribMulAction G M] [SMulCommClass G R M]

/-- A common linear transport preserves the signed submodule index. -/
@[simp]
theorem lengthIndex_smul (g : G) (U V : Submodule R M) :
    (g • U).lengthIndex (g • V) = U.lengthIndex V :=
  Submodule.lengthIndex_map (f := DistribSMul.toLinearMap R M g) (MulAction.injective g) U V

end Submodule

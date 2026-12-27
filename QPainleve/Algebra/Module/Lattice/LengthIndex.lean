/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import TauCeti.Algebra.Module.Lattice.LengthIndex
import TauCeti.RingTheory.Length.Free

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

variable {K : Type*} [DivisionRing K] [Module K M]

/-- The signed dimension of the quotient of two nested submodules computes
their relative length index. -/
theorem lengthIndex_eq_mul_of_finrank {U V : Submodule K M} {a : ℤ} {w : ℕ}
    (hw : (a = 1 ∧ V ≤ U ∧
        Module.finrank K (U ⧸ V.comap U.subtype) = w) ∨
      (a = -1 ∧ U ≤ V ∧
        Module.finrank K (V ⧸ U.comap V.subtype) = w)) :
    U.lengthIndex V = a * w := by
  rcases hw with ⟨rfl, hle, hw⟩ | ⟨rfl, hle, hw⟩
  · rw [Submodule.lengthIndex_of_le hle, Module.toNat_length_eq_finrank, hw, one_mul]
  · rw [← Submodule.neg_lengthIndex, Submodule.lengthIndex_of_le hle,
      Module.toNat_length_eq_finrank, hw, neg_one_mul]

end Submodule

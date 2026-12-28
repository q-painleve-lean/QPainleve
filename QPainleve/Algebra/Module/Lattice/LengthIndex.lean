/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.LengthIndex
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.RingTheory.Length.Free

/-!
# Signed length indices of finite chains and their linear transports
-/

public section

open scoped Pointwise

namespace Submodule

section

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {n : ℕ}
    {F : Fin (n + 1) → Submodule R M}
    (h : ∀ i : Fin n, (F i.castSucc).Commensurable (F i.succ))

include h

/-- Adjacent commensurability propagates from the first stage to every
stage, even for chains which are not monotone. -/
theorem Commensurable.of_succ (j : Fin (n + 1)) : (F 0).Commensurable (F j) := by
  induction j using Fin.induction with
  | zero => exact .refl _
  | succ i ih => exact ih.trans (h i)

/-- The change of relative length is the sum of the signed changes at
each step. The steps need not all point in the same direction. -/
theorem lengthIndex_eq_sum_succ :
    lengthIndex (F (Fin.last n)) (F 0) = ∑ i : Fin n, lengthIndex (F i.succ) (F i.castSucc) := by
  have he (i : Fin n) : lengthIndex (F i.succ) (F i.castSucc) =
      lengthIndex (F i.succ) (F 0) - lengthIndex (F i.castSucc) (F 0) :=
    eq_sub_iff_add_eq.mpr ((h i).symm.lengthIndex_add_lengthIndex
      (Commensurable.of_succ h i.castSucc).symm)
  simp_rw [he]
  rw [Fin.sum_univ_succ_sub_castSucc (fun j ↦ lengthIndex (F j) (F 0)), lengthIndex_self, sub_zero]

end

variable {R M G : Type*} [Ring R] [AddCommGroup M] [Module R M] [Group G]
    [DistribMulAction G M] [SMulCommClass G R M]

/-- A common linear transport preserves the signed submodule index. -/
@[simp]
theorem lengthIndex_smul (g : G) (U V : Submodule R M) :
    (g • U).lengthIndex (g • V) = U.lengthIndex V :=
  Submodule.lengthIndex_map (f := DistribSMul.toLinearMap R M g) (MulAction.injective g) U V

variable {K : Type*} [DivisionRing K] [Module K M]

/-- Comparable subspaces with finite interval are commensurable. -/
theorem Commensurable.of_le_of_finite {L U : Submodule K M} (h : L ≤ U)
    (hf : Module.Finite K (U.Subquotient L)) : L.Commensurable U := by
  refine commensurable_iff_finite.mpr ⟨?_, hf⟩
  rw [comap_subtype_eq_top.mpr h]
  infer_instance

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

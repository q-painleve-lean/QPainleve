/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.IntersectionForm
public import QPainleve.LinearAlgebra.Quotient.Cyclic

/-! # A cyclic quotient from a primitive vector in a rank-two lattice -/

public noncomputable section

variable {I : Type*} [Fintype I]

namespace Orientation

variable {N : Type*} [AddCommGroup N] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (i : I) {w : N} (hw : o.intersectionForm (v i) w = 1)

/-- If one vector admits an oriented complement, the charge quotient is
cyclic of modulus the gcd of the determinants with this vector. -/
def quotientEquivZMod :
    (N ⧸ (Fintype.linearCombination ℤ v).range) ≃ₗ[ℤ]
      ZMod (Finset.univ.gcd (o.intersectionForm (v i) ∘ v)).natAbs := by
  apply LinearMap.quotientEquivZModOfKerLE
  · intro z
    exact ⟨z • w, by rw [map_smul, hw, smul_eq_mul, mul_one]⟩
  · intro x hx
    have hz := LinearMap.mem_ker.mp hx
    have he := o.intersectionForm_smul_eq_sub (v i) w x
    rw [hw, one_smul, o.intersectionForm_swap (v i) x, hz, neg_zero, zero_smul, sub_zero] at he
    rw [Fintype.range_linearCombination, he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

@[simp] theorem quotientEquivZMod_mk (x : N) :
    o.quotientEquivZMod v i hw (Submodule.Quotient.mk x) =
      (o.intersectionForm (v i) x :
        ZMod (Finset.univ.gcd (o.intersectionForm (v i) ∘ v)).natAbs) := by
  erw [quotientEquivZMod, LinearMap.quotientEquivZModOfKerLE_mk]

/-- The class of an integer lifts to that multiple of the oriented complement. -/
@[simp] theorem quotientEquivZMod_symm_intCast (z : ℤ) :
    (o.quotientEquivZMod v i hw).symm (z :
      ZMod (Finset.univ.gcd (o.intersectionForm (v i) ∘ v)).natAbs) =
      Submodule.Quotient.mk (z • w) := by
  rw [LinearEquiv.symm_apply_eq, quotientEquivZMod_mk, map_smul, hw, smul_eq_mul, mul_one]

end Orientation

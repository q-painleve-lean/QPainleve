/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-! # A cokernel as a subquotient of images -/

public noncomputable section

open Function LinearMap Submodule

namespace Function.Exact

variable {R X Y Z W : Type*} [Ring R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z] [AddCommGroup W] [Module R W]
    {f : X →ₗ[R] Y} {g : Y →ₗ[R] Z} {i : Y →ₗ[R] W} {j : X →ₗ[R] W}
    (he : Exact f g) (hs : Surjective g) (hi : Injective i) (hj : i ∘ₗ f = j)

/-- In an exact presentation, embedding the middle term identifies the
quotient with the subquotient of the two images. -/
def rangeSubquotientEquiv :
    Z ≃ₗ[R] (LinearMap.range i).Subquotient (LinearMap.range j) :=
  (he.linearEquivOfSurjective hs).symm.trans <|
    (i.quotientEquivRangeQuotientMap (LinearMap.range f)
      ((ker_eq_bot.mpr hi).le.trans bot_le)).trans <|
      Submodule.quotEquivOfEq _ _ (by
        rw [LinearMap.rangeRestrict, LinearMap.map_codRestrict, ← range_comp, hj])

@[simp] theorem rangeSubquotientEquiv_apply (x : Y) :
    he.rangeSubquotientEquiv hs hi hj (g x) = Submodule.Quotient.mk (i.rangeRestrict x) := by
  rw [rangeSubquotientEquiv, LinearEquiv.trans_apply, linearEquivOfSurjective_symm_apply,
    LinearEquiv.trans_apply, quotientEquivRangeQuotientMap_apply_mk, Submodule.quotEquivOfEq_mk]

@[simp] theorem rangeSubquotientEquiv_symm_mk (x : Y) :
    (he.rangeSubquotientEquiv hs hi hj).symm (Submodule.Quotient.mk (i.rangeRestrict x)) =
      g x := by
  rw [← he.rangeSubquotientEquiv_apply hs hi hj, LinearEquiv.symm_apply_apply]

end Function.Exact

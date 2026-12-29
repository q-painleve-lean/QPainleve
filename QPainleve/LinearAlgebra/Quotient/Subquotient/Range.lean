/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient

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
    Submodule.Quotient.equiv _ _ (LinearEquiv.ofInjective i hi) (by
      apply map_injective_of_injective (LinearMap.range i).injective_subtype
      rw [← Submodule.map_comp, map_comap_eq, range_subtype,
        inf_eq_right.mpr (show LinearMap.range j ≤ LinearMap.range i by
          rw [← hj]; exact range_comp_le_range _ _)]
      change (LinearMap.range f).map i = _
      rw [← range_comp, hj])

@[simp] theorem rangeSubquotientEquiv_apply (x : Y) :
    he.rangeSubquotientEquiv hs hi hj (g x) = Submodule.Quotient.mk (i.rangeRestrict x) := by
  simp [rangeSubquotientEquiv]
  rfl

@[simp] theorem rangeSubquotientEquiv_symm_mk (x : Y) :
    (he.rangeSubquotientEquiv hs hi hj).symm (Submodule.Quotient.mk (i.rangeRestrict x)) =
      g x := by
  rw [← he.rangeSubquotientEquiv_apply hs hi hj, LinearEquiv.symm_apply_apply]

end Function.Exact

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Pushout.Basic
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Range

/-!
# The two subquotients of a pushout

Factoring each of the two images by their intersection recovers the
cokernel of the corresponding leg, even when the legs have kernels.
-/

public noncomputable section

namespace LinearMap.Pushout

variable {R A M N : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : A →ₗ[R] M) (g : A →ₗ[R] N)

local notation "L" => inl f g
local notation "D" => inr f g

local notation "U" => range (L) ⊓ range (D)

theorem range_inl_inf_range_inr_eq_range_inr_comp : (U) = range ((D).comp g) := by
  rw [range_inl_inf_range_inr_eq_range_inl_comp, show (L).comp f = (D).comp g from
    LinearMap.ext (inl_apply_eq_inr f g)]

/-- The left image modulo the overlap is the cokernel of the left leg. -/
def cokerEquivInlSubquotient : (M ⧸ range f) ≃ₗ[R] (range (L)).Subquotient (U) :=
  (exact_map_mkQ_range f).rangeSubquotientEquiv (range f).mkQ_surjective
    (i := L) (j := (L).comp f) (by rw [ker_inl]; exact LinearMap.map_le_range) rfl |>.trans
      (Submodule.quotEquivOfEq _ _ (by rw [range_inl_inf_range_inr_eq_range_inl_comp]))

/-- The right image modulo the overlap is the cokernel of the right leg. -/
def cokerEquivInrSubquotient : (N ⧸ range g) ≃ₗ[R] (range (D)).Subquotient (U) :=
  (exact_map_mkQ_range g).rangeSubquotientEquiv (range g).mkQ_surjective
    (i := D) (j := (D).comp g) (by rw [ker_inr]; exact LinearMap.map_le_range) rfl |>.trans
      (Submodule.quotEquivOfEq _ _ (by rw [range_inl_inf_range_inr_eq_range_inr_comp]))

@[simp] theorem cokerEquivInlSubquotient_mk (x : M) :
    cokerEquivInlSubquotient f g (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((L).rangeRestrict x) := by
  rw [cokerEquivInlSubquotient, LinearEquiv.trans_apply, ← Submodule.mkQ_apply,
    Function.Exact.rangeSubquotientEquiv_apply, Submodule.quotEquivOfEq_mk]

@[simp] theorem cokerEquivInrSubquotient_mk (y : N) :
    cokerEquivInrSubquotient f g (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ((D).rangeRestrict y) := by
  rw [cokerEquivInrSubquotient, LinearEquiv.trans_apply, ← Submodule.mkQ_apply,
    Function.Exact.rangeSubquotientEquiv_apply, Submodule.quotEquivOfEq_mk]

@[simp] theorem cokerEquivInlSubquotient_symm_mk (x : M) :
    (cokerEquivInlSubquotient f g).symm (Submodule.Quotient.mk ((L).rangeRestrict x)) =
      Submodule.Quotient.mk x :=
  (cokerEquivInlSubquotient f g).symm_apply_eq.mpr (cokerEquivInlSubquotient_mk f g x).symm

@[simp] theorem cokerEquivInrSubquotient_symm_mk (y : N) :
    (cokerEquivInrSubquotient f g).symm (Submodule.Quotient.mk ((D).rangeRestrict y)) =
      Submodule.Quotient.mk y :=
  (cokerEquivInrSubquotient f g).symm_apply_eq.mpr (cokerEquivInrSubquotient_mk f g y).symm

end LinearMap.Pushout

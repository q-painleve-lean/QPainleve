/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.Node.Basic
public import Mathlib.Algebra.DualNumber
import TauCeti.Algebra.DualNumber.Basic

/-!
# Cutting the split node by the sum of its coordinates

The intersection is the double origin over the entire base, including
in characteristic two. Its nilpotent direction is the first coordinate.
-/

public noncomputable section

open scoped DualNumber

namespace TauCeti.NodeAlgebra

variable (R : Type*) [CommRing R]

local notation "x" => coord (0 : R) 0
local notation "y" => coord (0 : R) 1
local notation "I" => Ideal.span {x + y}
local notation "π" => Ideal.Quotient.mkₐ R I

private theorem mk_y : π y = -π x := by
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm, ← map_add, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

private theorem mk_x_sq : π x * π x = 0 := by
  have h := congrArg (π) (coord_zero_mul_coord_one (0 : R))
  rw [map_mul, mk_y, mul_neg, map_zero, map_zero, neg_eq_zero] at h
  exact h

private def toDual : (NodeAlgebra R 0 ⧸ I) →ₐ[R] R[ε] :=
  Ideal.Quotient.liftₐ I (lift 0 ε (-ε) (by simp)) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    simp)

private def fromDual : R[ε] →ₐ[R] (NodeAlgebra R 0 ⧸ I) :=
  DualNumber.lift ⟨(Algebra.ofId R _, π x), mk_x_sq R, fun _ ↦ Commute.all _ _⟩

private theorem toDual_x : toDual R (π x) = ε := lift_coord_zero _ _ _ _

private theorem fromDual_eps : fromDual R ε = π x := DualNumber.lift_apply_eps _

/-- The sum of the two coordinates cuts out the dual numbers on the node. -/
def quotientCoordSumEquivDualNumber : (NodeAlgebra R 0 ⧸ I) ≃ₐ[R] R[ε] :=
  AlgEquiv.ofAlgHom (toDual R) (fromDual R)
    (DualNumber.algHom_ext (by rw [AlgHom.comp_apply, fromDual_eps, toDual_x]; rfl))
    (by
      apply Ideal.Quotient.algHom_ext
      apply hom_ext
      · simp only [AlgHom.comp_apply, toDual_x, fromDual_eps, AlgHom.id_apply]
      · simp only [AlgHom.comp_apply, mk_y, map_neg, toDual_x, fromDual_eps, AlgHom.id_apply])

@[simp] theorem quotientCoordSumEquivDualNumber_mk_coord_zero :
    quotientCoordSumEquivDualNumber R (Ideal.Quotient.mk I x) = ε :=
  toDual_x R

@[simp] theorem quotientCoordSumEquivDualNumber_mk_coord_one :
    quotientCoordSumEquivDualNumber R (Ideal.Quotient.mk I y) = -ε := by
  change toDual R (π y) = -ε
  rw [mk_y, map_neg, toDual_x]

@[simp] theorem quotientCoordSumEquivDualNumber_symm_eps :
    (quotientCoordSumEquivDualNumber R).symm ε = Ideal.Quotient.mk I x := by
  rw [AlgEquiv.symm_apply_eq, quotientCoordSumEquivDualNumber_mk_coord_zero]

/-- Over any nonzero base the coordinate-sum section has rank two. -/
theorem finrank_quotientCoordSum [Nontrivial R] :
    Module.finrank R (NodeAlgebra R 0 ⧸ I) = 2 := by
  rw [(quotientCoordSumEquivDualNumber R).toLinearEquiv.finrank_eq,
    Module.finrank_eq_card_basis (dualNumberBasis R), Fintype.card_fin]

end TauCeti.NodeAlgebra

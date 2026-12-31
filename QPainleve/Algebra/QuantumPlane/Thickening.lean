/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumPlane.Boundary
public import QPainleve.RingTheory.Ideal.PrincipalLayers
import QPainleve.LinearAlgebra.End.QuotientRangePow.Basic
import TauCeti.LinearAlgebra.Exact

/-!
# Infinitesimal thickenings of the quantum boundary

Each successive kernel is the node as a left module over the quantum
plane. Over the base ring, a basis is given by the pure powers on either
axis multiplied on the right by successive powers of the equation.
-/

public noncomputable section

open TauCeti NodeAlgebra LinearMap

namespace TauCeti.QuantumPlane

variable {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ)

local notation "A" => QuantumPlane (q : R)
local notation "D" => x (q : R) * y (q : R)
local notation "I" => Ideal.span {(D)}

local notation "red" => Submodule.factor (Ideal.pow_le_pow_right («I» := I) (Nat.le_succ n))

/-- The kernel of reduction from order `n + 1` to order `n` is the split node.
The underlying left-module identification is given by the principal layer. -/
def nodeEquivKerReduction : NodeAlgebra R 0 ≃ₗ[R] ↥(ker (red)) :=
  (quotientXYEquivNode q).symm.toLinearEquiv.trans
    (((Ideal.exact_principalLayer_factor (D) n).linearEquivOfInjective
      (Ideal.principalLayer_injective _ _ (isRightRegular_xy q))).restrictScalars R)

/-- The layer map can be computed with any lift of a function on the node. -/
@[simp↓ high] theorem coe_nodeEquivKerReduction_toNode (a : A) :
    (nodeEquivKerReduction q n (toNode (q : R) a) : A ⧸ ((I) ^ (n + 1))) =
      Ideal.Quotient.mk _ (a * (D) ^ n) := by
  rw [← quotientXYEquivNode_mk]
  simp only [nodeEquivKerReduction, LinearEquiv.trans_apply, AlgEquiv.toLinearEquiv_apply,
    LinearEquiv.restrictScalars_apply, Function.Exact.coe_linearEquivOfInjective_apply,
    AlgEquiv.symm_apply_apply, Ideal.principalLayer_mk]

@[simp] theorem coe_nodeEquivKerReduction_apply (z : NodeAlgebra R 0) :
    (nodeEquivKerReduction q n z : A ⧸ ((I) ^ (n + 1))) =
      Ideal.Quotient.mk _ (liftAxes (q : R) z * (D) ^ n) := by
  simpa only [toNode_liftAxes] using coe_nodeEquivKerReduction_toNode q n (liftAxes (q : R) z)

/-- The left action on each layer factors through the restriction to the node. -/
theorem nodeEquivKerReduction_toNode_mul (a : A) (z : NodeAlgebra R 0) :
    nodeEquivKerReduction q n (toNode (q : R) a * z) = a • nodeEquivKerReduction q n z := by
  obtain ⟨b, rfl⟩ := toNode_surjective (q : R) z
  apply Subtype.ext
  rw [← map_mul, Submodule.coe_smul_of_tower, coe_nodeEquivKerReduction_toNode,
    coe_nodeEquivKerReduction_toNode, mul_assoc]
  rfl

private theorem exists_basis_quotient_boundary_pow :
    ∃ b : Module.Basis (Fin n × ℤ) R (A ⧸ ((I) ^ n)), ∀ (j : Fin n) (i : ℤ),
      b (j, i) = Ideal.Quotient.mk _ (liftAxes (q : R) (Z 0 i) * (D) ^ j.val) := by
  let U := mulRight R (D)
  let e : (A ⧸ range U) ≃ₗ[R] NodeAlgebra R 0 :=
    Function.Exact.linearEquivOfSurjective (g := (toNode (q : R)).toLinearMap)
      (exact_mul_xy_toNode q) (toNode_surjective (q : R))
  let v := fun i ↦ liftAxes (q : R) (Z 0 i)
  have hv (i : ℤ) : (range U).mkQ (v i) = ((slabBasis (0 : R)).map e.symm) i := by
    rw [Module.Basis.map_apply, LinearEquiv.eq_symm_apply, slabBasis_apply]
    exact toNode_liftAxes _ _
  obtain ⟨b, hb⟩ := Module.End.exists_basis_quotient_range_pow
    (U := U) (isRightRegular_xy q) _ v hv n
  let t := Submodule.quotEquivOfEq _ _ (Ideal.range_pow_mulRight R (D) n)
  refine ⟨b.map t, fun j i ↦ ?_⟩
  refine (Module.Basis.map_apply b t (j, i)).trans ?_
  rw [hb, Submodule.mkQ_apply]
  refine (Submodule.quotEquivOfEq_mk _ _ (Ideal.range_pow_mulRight R (D) n) _).trans ?_
  simp only [U, pow_mulRight, mulRight_apply]
  rfl

/-- A basis of the order-`n` quotient indexed by a layer and an integer.
Negative indices denote powers of `x`, positive ones powers of `y`, and
index zero gives the common constant term of the two axes. -/
def boundaryBasis : Module.Basis (Fin n × ℤ) R (A ⧸ ((I) ^ n)) :=
  (exists_basis_quotient_boundary_pow q n).choose

@[simp] theorem boundaryBasis_apply (j : Fin n) (i : ℤ) :
    boundaryBasis q n (j, i) = Ideal.Quotient.mk _ (liftAxes (q : R) (Z 0 i) * (D) ^ j.val) :=
  (exists_basis_quotient_boundary_pow q n).choose_spec j i

/-- All boundary thickenings are free over the base ring. -/
theorem free_quotient_boundary_pow : Module.Free R (A ⧸ ((I) ^ n)) :=
  Module.Free.of_basis (boundaryBasis q n)

end TauCeti.QuantumPlane

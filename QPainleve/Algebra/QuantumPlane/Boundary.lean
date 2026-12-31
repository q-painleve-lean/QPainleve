/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.QuantumGroups.QuantumPlane.Basic
public import TauCeti.RingTheory.Node.BranchSequence
public import TauCeti.RingTheory.Node.NormalForm
import TauCeti.RingTheory.Ideal.Quotient.KerEquiv

/-!
# The boundary of the quantum plane

The divisor cut out by `xy` is the ordinary node over the coefficient ring.
In the ordered monomial basis, right multiplication by `xy` shifts both
exponents and introduces a unit. The remaining monomials lift the two axes,
with their constant term counted once. This gives a resolution by free left
modules that splits over the base ring.
-/

public noncomputable section

open TauCeti NodeAlgebra Polynomial

namespace TauCeti.QuantumPlane

variable {R : Type*} [CommRing R]

section Restriction

variable (q : R)

/-- Restrict to the two axes. The two products of the coordinates vanish,
so the restriction exists even for a noninvertible parameter. -/
def toNode : QuantumPlane q →ₐ[R] NodeAlgebra R 0 :=
  lift (coord 0 0) (coord 0 1) (by
    rw [mul_comm (coord _ 1), coord_zero_mul_coord_one, map_zero, smul_zero])

@[simp] theorem toNode_x : toNode q (x q) = coord 0 0 := lift_x _
@[simp] theorem toNode_y : toNode q (y q) = coord 0 1 := lift_y _

@[simp] theorem toNode_basis_zero_left (k : ℕ) :
    toNode q (basis q (0, k)) = coord 0 0 ^ k := by simp [basis_apply]

@[simp] theorem toNode_basis_zero_right (j : ℕ) :
    toNode q (basis q (j, 0)) = coord 0 1 ^ j := by simp [basis_apply]

@[simp] theorem toNode_basis_succ_succ (j k : ℕ) :
    toNode q (basis q (j + 1, k + 1)) = 0 := by
  rw [basis_apply, map_mul, map_pow, map_pow, toNode_y, toNode_x, mul_comm,
    coord_zero_pow_mul_coord_one_pow, Nat.succ_min_succ, zero_pow (Nat.succ_ne_zero _),
    map_zero, zero_mul]

/-- Lift a function on the node by retaining just the two pure-power parts. -/
def liftAxes : NodeAlgebra R 0 →ₗ[R] QuantumPlane q :=
  (slabBasis (0 : R)).constr R fun n ↦ if n < 0 then x q ^ n.natAbs else y q ^ n.natAbs

@[simp] theorem liftAxes_Z (n : ℤ) :
    liftAxes q (Z 0 n) = if n < 0 then x q ^ n.natAbs else y q ^ n.natAbs := by
  rw [liftAxes, ← slabBasis_apply, Module.Basis.constr_basis]

@[simp] theorem liftAxes_coord_zero_pow (n : ℕ) :
    liftAxes q (coord 0 0 ^ n) = x q ^ n := by
  rw [← Z_neg_natCast, liftAxes_Z]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [ite_eq_left (by omega), Int.natAbs_neg, Int.natAbs_natCast]

@[simp] theorem liftAxes_coord_one_pow (n : ℕ) :
    liftAxes q (coord 0 1 ^ n) = y q ^ n := by
  rw [← Z_natCast, liftAxes_Z, ite_eq_right (by omega), Int.natAbs_natCast]

@[simp] theorem liftAxes_one : liftAxes q 1 = 1 := by
  simpa only [pow_zero] using liftAxes_coord_zero_pow q 0

@[simp] theorem liftAxes_coord_zero : liftAxes q (coord 0 0) = x q := by
  simpa only [pow_one] using liftAxes_coord_zero_pow q 1

@[simp] theorem liftAxes_coord_one : liftAxes q (coord 0 1) = y q := by
  simpa only [pow_one] using liftAxes_coord_one_pow q 1

@[simp] theorem toNode_liftAxes (a : NodeAlgebra R 0) : toNode q (liftAxes q a) = a := by
  induction a using NodeAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | smul_Z b n =>
    rw [map_smul, map_smul, liftAxes_Z, Z_def]
    split <;> simp

theorem toNode_surjective : Function.Surjective (toNode q) :=
  Function.RightInverse.surjective (toNode_liftAxes q)

/-- The two restrictions substitute `(X,0)` and `(0,X)` for the generators. -/
theorem branchMap_comp_toNode :
    (branchMap R).comp (toNode q) =
      lift (q := q) (X, 0) (0, X) (by ext <;> simp) := by
  apply algHom_ext
  · rw [AlgHom.comp_apply, toNode_x, branchMap_coord_zero, lift_x]
  · rw [AlgHom.comp_apply, toNode_y, branchMap_coord_one, lift_y]

/-- A pair of branch polynomials comes from the quantum plane exactly when
their constant terms coincide. -/
theorem mem_range_branchMap_comp_toNode_iff (p : R[X] × R[X]) :
    p ∈ ((branchMap R).comp (toNode q)).range ↔ p.1.coeff 0 = p.2.coeff 0 := by
  rw [← mem_range_branchMap_iff, AlgHom.mem_range, AlgHom.mem_range,
    (toNode_surjective q).exists]
  rfl

end Restriction

variable (q : Rˣ)

local notation "A" => QuantumPlane (q : R)
local notation "B" => basis (q : R)
local notation "D" => x (q : R) * y (q : R)

/-- Right multiplication by the boundary equation on the ordered monomials. -/
theorem basis_mul_xy {S : Type*} [CommSemiring S] (t : S) (j k : ℕ) :
    basis t (j, k) * (x t * y t) = t ^ (k + 1) • basis t (j + 1, k + 1) := by
  rw [x_eq_basis, y_eq_basis, basis_mul_basis, mul_smul_comm, basis_mul_basis,
    smul_smul, one_mul, zero_add, mul_one, pow_one, pow_succ']

/-- Divide the mixed monomials by `xy` on the right, discarding the two axes. -/
def divXY : A →ₗ[R] A :=
  (B).constr R fun
    | (0, _) | (_, 0) => 0
    | (j + 1, k + 1) => ((q⁻¹ : Rˣ) : R) ^ (k + 1) • B (j, k)

@[simp] theorem divXY_basis_zero_left (k : ℕ) : divXY q (B (0, k)) = 0 := by
  rw [divXY, Module.Basis.constr_basis]

@[simp] theorem divXY_basis_zero_right (j : ℕ) : divXY q (B (j, 0)) = 0 := by
  rw [divXY, Module.Basis.constr_basis]
  cases j <;> rfl

@[simp] theorem divXY_basis_succ_succ (j k : ℕ) :
    divXY q (B (j + 1, k + 1)) = ((q⁻¹ : Rˣ) : R) ^ (k + 1) • B (j, k) := by
  rw [divXY, Module.Basis.constr_basis]

@[simp] theorem divXY_x_pow (k : ℕ) : divXY q (x (q : R) ^ k) = 0 := by
  simpa only [basis_apply, pow_zero, one_mul] using divXY_basis_zero_left q k

@[simp] theorem divXY_y_pow (j : ℕ) : divXY q (y (q : R) ^ j) = 0 := by
  simpa only [basis_apply, pow_zero, mul_one] using divXY_basis_zero_right q j

@[simp] theorem divXY_one : divXY q 1 = 0 := by
  simpa only [pow_zero] using divXY_x_pow q 0

@[simp] theorem divXY_x : divXY q (x (q : R)) = 0 := by
  simpa only [pow_one] using divXY_x_pow q 1

@[simp] theorem divXY_y : divXY q (y (q : R)) = 0 := by
  simpa only [pow_one] using divXY_y_pow q 1

@[simp] theorem divXY_mul_xy (a : A) : divXY q (a * (D)) = a := by
  suffices (divXY q).comp (LinearMap.mulRight R (D)) = LinearMap.id from
    DFunLike.congr_fun this a
  apply (B).ext
  rintro ⟨j, k⟩
  rw [LinearMap.comp_apply, LinearMap.mulRight_apply, basis_mul_xy, map_smul,
    divXY_basis_succ_succ]
  simp only [smul_smul, ← mul_pow, Units.mul_inv, one_pow, one_smul, LinearMap.id_apply]

@[simp] theorem divXY_xy : divXY q (D) = 1 := by
  simpa only [one_mul] using divXY_mul_xy q 1

/-- The pure and mixed monomials give complementary summands over the base. -/
theorem liftAxes_add_divXY (a : A) :
    liftAxes (q : R) (toNode (q : R) a) + divXY q a * (D) = a := by
  suffices (liftAxes (q : R)).comp (toNode (q : R)).toLinearMap +
      (LinearMap.mulRight R (D)).comp (divXY q) = LinearMap.id from
    DFunLike.congr_fun this a
  apply (B).ext
  rintro ⟨j, k⟩
  simp only [LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.mulRight_apply, LinearMap.id_apply]
  match j, k with
  | 0, k => simp [basis_apply]
  | j + 1, 0 => simp [basis_apply]
  | j + 1, k + 1 =>
    rw [divXY_basis_succ_succ, smul_mul_assoc, basis_mul_xy, smul_smul, ← mul_pow,
      Units.inv_mul, one_pow, one_smul, add_eq_right]
    rw [toNode_basis_succ_succ, map_zero]

@[simp] theorem divXY_liftAxes (a : NodeAlgebra R 0) :
    divXY q (liftAxes (q : R) a) = 0 := by
  have h := liftAxes_add_divXY q (liftAxes (q : R) a)
  rw [toNode_liftAxes, add_eq_left] at h
  simpa only [h, map_zero] using (divXY_mul_xy q (divXY q (liftAxes (q : R) a))).symm

/-- The boundary equation is right regular even over a nonreduced base. -/
theorem isRightRegular_xy : IsRightRegular (D) :=
  Function.LeftInverse.injective (divXY_mul_xy q)

/-- Right multiplication by the boundary equation gives a free left-module
resolution of the node, split as a sequence of base modules. -/
theorem exact_mul_xy_toNode : Function.Exact (fun a : A ↦ a * (D)) (toNode (q : R)) := by
  intro a
  refine ⟨fun h ↦ ⟨divXY q a, ?_⟩, ?_⟩
  · simpa only [h, map_zero, zero_add] using liftAxes_add_divXY q a
  · rintro ⟨b, rfl⟩
    simp only [map_mul, toNode_x, toNode_y, coord_zero_mul_coord_one, map_zero, mul_zero]

/-- The principal left ideal generated by `xy` is the kernel of restriction. -/
theorem ker_toNode :
    RingHom.ker (toNode (q : R) : A →+* NodeAlgebra R 0) = Ideal.span {(D)} := by
  ext a
  rw [RingHom.mem_ker, Ideal.mem_span_singleton']
  exact exact_mul_xy_toNode q a

instance isTwoSided_span_xy : (Ideal.span {(D)}).IsTwoSided := by
  rw [← ker_toNode]
  infer_instance

/-- The quotient by the boundary equation identifies the two generators
with the ordinary coordinates on the two branches. -/
def quotientXYEquivNode : (A ⧸ Ideal.span {(D)}) ≃ₐ[R] NodeAlgebra R 0 :=
  TauCeti.Ideal.quotientAlgEquivOfKerEq (toNode_surjective (q : R)) (ker_toNode q)

@[simp] theorem quotientXYEquivNode_mk (a : A) :
    quotientXYEquivNode q (Ideal.Quotient.mk _ a) = toNode (q : R) a :=
  TauCeti.Ideal.quotientAlgEquivOfKerEq_mk _ _ a

@[simp] theorem quotientXYEquivNode_symm_apply (a : NodeAlgebra R 0) :
    (quotientXYEquivNode q).symm a = Ideal.Quotient.mk _ (liftAxes (q : R) a) := by
  simpa only [quotientXYEquivNode, toNode_liftAxes] using
    TauCeti.Ideal.quotientAlgEquivOfKerEq_symm_apply
      (toNode_surjective (q : R)) (ker_toNode q) (liftAxes (q : R) a)

end TauCeti.QuantumPlane

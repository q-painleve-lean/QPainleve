/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Operators
public import TauCeti.Algebra.MonoidAlgebra.Twisted.Grading

/-!
# Projection grading of the integral quantum torus

A character determines the grading without an oriented complement. A complement
gives coordinates on each homogeneous piece, but does not enter its definition.

For an orientation `o`, use `o.projectionGrade h q x n` for the degree-`n` submodule
of `QPainleve.IntegralTorus.OrientedTorus o h q`.
-/

public noncomputable section

open Module Multiplicative TauCeti TwistedMonoidAlgebra

open QPainleve.IntegralTorus

namespace Orientation

variable {N : Type*} [AddCommGroup N] [Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (h : finrank ℤ N = 2) {R : Type*} [CommSemiring R] (q : Rˣ)

local notation "A" => OrientedTorus o h q
local notation "v" x:arg => o.transverse h x

/-- The component with determinant `n` against the projection character `x`. -/
abbrev projectionGrade (x : Dual ℤ N) : ℤ → Submodule R (A) :=
  gradeByAddHom R (Dual ℤ N) (orientedFactor o h q)
    (LinearMap.applyₗ (R := ℤ) (M₂ := ℤ) (v x)).toAddMonoidHom

variable (x : Dual ℤ N)

local notation "G" => projectionGrade o h q x

/-- Membership tests the degree of every character occurring with nonzero coefficient. -/
theorem mem_projectionGrade_iff (n : ℤ) (a : A) :
    a ∈ G n ↔ ∀ m ∈ ((TwistedMonoidAlgebra.basis R _ (orientedFactor o h q)).repr a).support,
      m.toAdd (v x) = n :=
  mem_gradeByHom_iff R _ _ _ n a

theorem of_mem_projectionGrade (m : Dual ℤ N) :
    (of (ofAdd m) : A) ∈ G (m (v x)) :=
  of_mem_gradeByHom R _ _ _ (ofAdd m)

/-- The normalized Laurent variable, a unit of degree zero. -/
def projectionX : (A)ˣ :=
  Units.map (algebraMap R (A)) q * (isUnit_of (α := orientedFactor o h q) (ofAdd x)).unit

local notation "X" => projectionX o h q x

@[simp] theorem coe_projectionX : ((X) : A) = (q : R) • of (ofAdd x) := by
  simp [projectionX, Algebra.smul_def]

theorem projectionX_mem_projectionGrade : ((X) : A) ∈ G 0 := by
  rw [coe_projectionX]
  exact (G 0).smul_mem _ (by simpa using of_mem_projectionGrade o h q x x)

variable {x} {w : N} (hw : x w = 1)

include hw in
/-- The coordinate operator associated to a transverse vector is the
image of the intrinsic Laurent variable. -/
theorem rayOperatorEquiv_X_eq_map_projectionX {B : Type*} [Semiring B] [Algebra R B]
    (a : (A) →ₐ[R] B) :
    (rayOperatorEquiv o h q hw a).X = Units.map a (X) := by
  apply Units.ext
  rw [rayOperatorEquiv_X, Units.coe_map, MonoidHom.coe_ofClass, coe_projectionX, map_smul]

variable {y : Dual ℤ N} (hy : y (o.transverse h x) = 1)

include hy in
/-- Shearing the complement by a multiple of the projection character
multiplies the shift on the left by the corresponding power of `X`. -/
theorem of_add_smul_projection (k : ℤ) :
    (of (ofAdd (y + k • x)) : A) = (↑((X) ^ k) : A) * of (ofAdd y) := by
  obtain ⟨w, hw, he⟩ := o.exists_apply_eq_one_and_intersectionForm_eq h hy
  have hyw : y w = 0 := by rw [← he, o.intersectionForm_self]
  let a := AlgHom.id R (A)
  have hx : (rayOperatorEquiv o h q hw a).X = X :=
    rayOperatorEquiv_X_eq_map_projectionX o h q hw a
  have hk : weight (k, 1) = 0 := by simp [weight_of_isCoprime isCoprime_one_right]
  have eq := apply_of_eq_ordered o h q hw a (y + k • x)
  simp only [LinearMap.add_apply, hyw, LinearMap.smul_apply, hw, smul_eq_mul, mul_one, zero_add,
    o.apply_transverse, mul_zero, add_zero, hx] at eq
  rw [hy, hk, zpow_zero, Units.val_one, one_smul, zpow_one, Units.val_mul,
    rayOperatorEquiv_F, he] at eq
  exact eq

/-- The characters of degree `n` are indexed by their values on any
vector on which the projection character takes value one. -/
private def projectionIndexEquiv (n : ℤ) :
    {m : Multiplicative (Dual ℤ N) // m.toAdd (v x) = n} ≃ ℤ where
  toFun m := m.val.toAdd w
  invFun k := ⟨ofAdd (k • x + n • o.intersectionForm w), by simp [hw]⟩
  left_inv m := by
    apply Subtype.ext
    apply Multiplicative.toAdd.injective
    simpa only [toAdd_ofAdd, m.property] using (o.dual_decomposition h hw m.val.toAdd).symm
  right_inv k := by simp [hw]

private theorem projectionIndexEquiv_symm_apply (n k : ℤ) :
    ((projectionIndexEquiv o h hw n).symm k).val =
      ofAdd (k • x + n • o.intersectionForm w) := by rfl

local notation "op" => rayOperatorEquiv o h q hw (AlgHom.id R (A))

/-- The basis of the homogeneous component given by ordered products of
Laurent powers and a fixed power of the shift. -/
def projectionBasis (n : ℤ) : Basis ℤ R (G n) :=
  (((basisGradeBy R _ (orientedFactor o h q) (fun m ↦ m.toAdd (v x)) n).map
    (LinearEquiv.ofEq _ _ (gradeByAddHom_eq R _ (orientedFactor o h q)
      (LinearMap.applyₗ (R := ℤ) (M₂ := ℤ) (v x)).toAddMonoidHom n).symm)).reindex
    (projectionIndexEquiv o h hw n)).unitsSMul (fun k ↦ q ^ (-weight (k, n)))

@[simp] theorem coe_projectionBasis (n k : ℤ) :
    (projectionBasis o h q hw n k : A) = (↑((X) ^ k) : A) * ↑((op).F ^ n) := by
  let m := k • x + n • o.intersectionForm w
  have he := apply_of_eq_ordered o h q hw (AlgHom.id R (A)) m
  have h₀ : m w = k := by simp [m, hw]
  have h₁ : m (v x) = n := by simp [m, hw]
  rw [h₀, h₁, AlgHom.id_apply] at he
  have hx : (op).X = X := rayOperatorEquiv_X_eq_map_projectionX o h q hw (AlgHom.id R (A))
  rw [hx] at he
  erw [projectionBasis, Basis.unitsSMul_apply, Basis.reindex_apply, Units.smul_def,
    Submodule.coe_smul_of_tower, Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    coe_basisGradeBy, projectionIndexEquiv_symm_apply]
  change ((q ^ (-weight (k, n)) : Rˣ) : R) • (of (ofAdd m) : A) = _
  rw [he, smul_smul, ← Units.val_mul, zpow_neg, inv_mul_cancel, Units.val_one, one_smul,
    Units.val_mul]

/-- Every integer power of the chosen shift has its indicated degree. -/
theorem zpow_F_mem_projectionGrade (n : ℤ) : (↑((op).F ^ n) : A) ∈ G n := by
  simpa only [coe_projectionBasis, zpow_zero, Units.val_one, one_mul] using
    (projectionBasis o h q hw n 0).property

end Orientation

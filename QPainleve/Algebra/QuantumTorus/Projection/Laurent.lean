/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Projection.Basic
public import QPainleve.LinearAlgebra.Dual.Primitive
public import TauCeti.Algebra.Algebra.Tower
public import TauCeti.Algebra.Polynomial.Laurent.Basic

/-! # Laurent coordinates on the components of a character projection -/

public noncomputable section

open Module Multiplicative TauCeti TwistedMonoidAlgebra

open QPainleve.IntegralTorus

namespace Orientation

variable {N : Type*} [AddCommGroup N] [Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (h : finrank ℤ N = 2) {R : Type*} [CommSemiring R] (q : Rˣ)

local notation "A" => OrientedTorus o h q
local notation "v" x:arg => o.transverse h x

open LaurentPolynomial

variable {x : Dual ℤ N} {w : N} (hw : x w = 1)

local notation "G" => projectionGrade o h q x
local notation "X" => projectionX o h q x
local notation "U" => rayOperatorEquiv o h q hw (AlgHom.id R (A))
local notation "Y" => Operators.F (U)
local notation "inc" => laurentEval (R := R) (X)

/-- Laurent coordinates in degree `n` with respect to the chosen shift.
The Laurent coefficient is on the left of the shift. -/
def projectionLaurentEquiv (n : ℤ) : R[T;T⁻¹] ≃ₗ[R] G n :=
  (AddMonoidAlgebra.basis ℤ R).equiv (projectionBasis o h q hw n) (Equiv.refl _)

local notation "E" => projectionLaurentEquiv o h q hw

@[simp] theorem projectionLaurentEquiv_T (n k : ℤ) :
    E n (T k) = projectionBasis o h q hw n k :=
  Basis.equiv_apply (AddMonoidAlgebra.basis ℤ R) k _ _

@[simp] theorem projectionLaurentEquiv_symm_projectionBasis (n k : ℤ) :
    (E n).symm (projectionBasis o h q hw n k) = T k :=
  (LinearEquiv.symm_apply_eq _).mpr (projectionLaurentEquiv_T o h q hw n k).symm

@[simp] theorem coe_projectionLaurentEquiv (n : ℤ) (p : R[T;T⁻¹]) :
    (E n p : A) = (inc) p * ↑((Y) ^ n) := by
  suffices (G n).subtype.comp (E n).toLinearMap =
      (LinearMap.mulRight R (↑((Y) ^ n) : A)).comp (inc).toLinearMap from
    DFunLike.congr_fun this p
  apply (AddMonoidAlgebra.basis ℤ R).ext
  intro k
  change (E n (T k) : A) = (inc) (T k) * _
  rw [projectionLaurentEquiv_T, coe_projectionBasis, laurentEval_T]

@[simp] theorem laurentEval_projectionLaurentEquiv_symm {n : ℤ} (a : G n) :
    (inc) ((E n).symm a) = (a : A) * ↑((Y) ^ (-n)) := by
  obtain ⟨p, rfl⟩ := (E n).surjective a
  rw [LinearEquiv.symm_apply_apply, coe_projectionLaurentEquiv, zpow_neg,
    mul_assoc, Units.mul_inv, mul_one]

/-- Every homogeneous element has a unique Laurent coefficient. -/
theorem mem_projectionGrade_iff_existsUnique (n : ℤ) (a : A) :
    a ∈ G n ↔ ∃! p : R[T;T⁻¹], (inc) p * ↑((Y) ^ n) = a := by
  simp only [← coe_projectionLaurentEquiv]
  refine Iff.trans ?_
    ((E n).toEquiv.existsUnique_congr_right (q := fun b : G n ↦ (b : A) = a)).symm
  rw [Subtype.val_injective.existsUnique_iff_exists]
  simp

/-- Every homogeneous element moves past Laurent coefficients by rescaling
the variable. This does not require the projection to be primitive. -/
theorem mul_laurentEval_of_mem_projectionGrade {n : ℤ} {a : A} (ha : a ∈ G n)
    (p : R[T;T⁻¹]) : a * (inc) p = (inc) (rescale R (q ^ n) p) * a := by
  apply TauCeti.mul_laurentEval
  rw [coe_projectionX, mul_smul_comm, smul_mul_assoc, smul_comm (↑(q ^ n) : R)]
  apply congrArg ((q : R) • ·)
  rw [projectionGrade, gradeByAddHom_eq, gradeBy_eq_span_basis] at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨m, hm, rfl⟩ := ha
    change m.toAdd (v x) = n at hm
    have he : dualSkew o h m.toAdd x = n := by
      rw [dualSkew_apply, ← o.intersectionForm_transverse h x,
        o.intersectionForm_intersectionFormEquiv_symm, hm]
    rw [TwistedMonoidAlgebra.basis_apply, ← he]
    exact oriented_comm o h q m.toAdd x
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, mul_add, smul_add, ha, hb]
  | smul r a _ ha => rw [smul_mul_assoc, mul_smul_comm, ha, smul_comm]

/-- In any two degrees, multiplication uses exactly the shift of the
second Laurent coefficient by the first degree. -/
theorem projectionLaurentEquiv_mul (i j : ℤ) (p r : R[T;T⁻¹]) :
    (E i p : A) * (E j r : A) = (E (i + j) (p * rescale R (q ^ i) r) : A) := by
  rw [coe_projectionLaurentEquiv, coe_projectionLaurentEquiv, coe_projectionLaurentEquiv,
    map_mul, zpow_add, Units.val_mul, mul_assoc, ← mul_assoc (↑((Y) ^ i) : A),
    mul_laurentEval_of_mem_projectionGrade o h q (zpow_F_mem_projectionGrade o h q hw i),
    mul_assoc, mul_assoc]

/-- The product of ordered basis elements picks up the commutation factor
from the shift of the first element and the Laurent exponent of the second. -/
theorem projectionBasis_mul (i j k l : ℤ) :
    (projectionBasis o h q hw i k : A) * (projectionBasis o h q hw j l : A) =
      ((q ^ (i * l) : Rˣ) : R) • (projectionBasis o h q hw (i + j) (k + l) : A) := by
  rw [← projectionLaurentEquiv_T, ← projectionLaurentEquiv_T,
    ← projectionLaurentEquiv_T, projectionLaurentEquiv_mul, rescale_T, ← zpow_mul,
    mul_left_comm, ← T_add, ← smul_eq_C_mul, map_smul, Submodule.coe_smul_of_tower]

variable (hx : IsPrimitive x)

include hx in
/-- The submodule product realizes addition of degrees. -/
theorem projectionGrade_mul (i j : ℤ) : G i * G j = G (i + j) := by
  obtain ⟨w, hw⟩ := Dual.isPrimitive_iff_exists_apply_eq_one.mp hx
  let e := projectionLaurentEquiv o h q hw
  refine le_antisymm (Submodule.mul_le.mpr fun _ ha _ hb ↦ SetLike.mul_mem_graded ha hb) ?_
  intro a ha
  obtain ⟨p, hp⟩ := (e (i + j)).surjective ⟨a, ha⟩
  have he := projectionLaurentEquiv_mul o h q hw i j p 1
  rw [map_one (rescale R _), mul_one, hp] at he
  exact (show (e i p : A) * (e j 1 : A) = a from he) ▸
    Submodule.mul_mem_mul (e i p).property (e j 1).property

include hx in
/-- In degree zero the algebra consists precisely of the Laurent polynomials
in `X`, with no choice of shift appearing in the description. -/
theorem mem_projectionGrade_zero_iff (a : A) :
    a ∈ G 0 ↔ ∃! p : R[T;T⁻¹], (inc) p = a := by
  obtain ⟨w, hw⟩ := Dual.isPrimitive_iff_exists_apply_eq_one.mp hx
  simpa only [zpow_zero, Units.val_one, mul_one] using
    mem_projectionGrade_iff_existsUnique o h q hw 0 a

end Orientation

namespace QPainleve.IntegralTorus

open LaurentPolynomial

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {x : Dual ℤ N} {w : N} (hw : x w = 1)

variable {R M : Type*} [CommSemiring R] {q : Rˣ} [AddCommMonoid M] [Module R M]
    (a : OrientedTorus o h q →ₐ[R] Module.End R M)

local notation "p" => rayOperatorEquiv o h q hw a

local notation "X" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)

/-- In projection coordinates the Laurent variable acts by the first ray operator. -/
theorem lsmul_T_one_eq_rayOperatorEquiv_X :
    letI := Module.compHom M (laurentEval (R := R) X).toRingHom
    haveI := AlgHom.isScalarTower_compHom (laurentEval (R := R) X) (M := M)
    Algebra.lsmul R R M (T 1 : R[T;T⁻¹]) = (p).X.val := by
  let := Module.compHom M (laurentEval (R := R) X).toRingHom
  have := AlgHom.isScalarTower_compHom (laurentEval (R := R) X) (M := M)
  rw [o.rayOperatorEquiv_X_eq_map_projectionX h q hw a]
  exact laurentEval_T_one (R := R) X

end QPainleve.IntegralTorus

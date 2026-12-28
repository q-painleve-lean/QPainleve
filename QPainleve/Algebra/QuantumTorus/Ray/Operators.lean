/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Orientation.RayBasis
public import QPainleve.Algebra.QuantumTorus.Oriented.Basic

/-! # Operators of the oriented torus in coordinates adapted to a ray

The operator pair consists of q times the degree-one character and the
unscaled boundary character, in that order.
-/

public noncomputable section

open Module Module.Basis Multiplicative TauCeti TwistedMonoidAlgebra

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (h : finrank ℤ N = 2) {R : Type*} [CommSemiring R] (q : Rˣ)
    {A : Type*} [Semiring A] [Algebra R A] {v : N} {m : Dual ℤ N} (hm : m v = 1)

local notation "T" => OrientedTorus o h q
local notation "β" => o.intersectionForm v

local notation "e" => coordinateEquiv o h q (o.rayBasis_orientation h hm)

/-- In the basis dual to the degree-one and boundary characters, an
algebra representation amounts to a pair of invertible operators. -/
def rayOperatorEquiv : (T →ₐ[R] A) ≃ Operators q A :=
  ((e).arrowCongr AlgEquiv.refl).trans operatorEquiv

local notation "P" => rayOperatorEquiv o h q hm

@[simp] theorem rayOperatorEquiv_X (a : T →ₐ[R] A) :
    (((P) a).X : A) = (q : R) • a (of (ofAdd m)) := by
  rw [rayOperatorEquiv, Equiv.trans_apply, operatorEquiv_apply]
  change ((operators (a.comp (e).symm.toAlgHom)).X : A) = _
  have hx : e (of (ofAdd m)) = Z q (1, 0) := by simp [hm]
  rw [operators_X, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, ← hx, AlgEquiv.symm_apply_apply]

@[simp] theorem rayOperatorEquiv_F (a : T →ₐ[R] A) :
    (((P) a).F : A) = a (of (ofAdd β)) := by
  rw [rayOperatorEquiv, Equiv.trans_apply, operatorEquiv_apply]
  change ((operators (a.comp (e).symm.toAlgHom)).F : A) = _
  have hx : e (of (ofAdd β)) = Z q (0, 1) := by simp [hm]
  rw [operators_F, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, ← hx, AlgEquiv.symm_apply_apply]

/-- Evaluate a ray operator pair by passing to the integral torus in ray coordinates. -/
theorem rayOperatorEquiv_symm_apply (p : Operators q A) (z : T) :
    (P).symm p z = p.lift (e z) := by
  rw [rayOperatorEquiv, Equiv.symm_trans_apply, operatorEquiv_symm_apply]
  rfl

/-- Every homogeneous monomial has the ordered expansion in these operators. -/
@[simp] theorem rayOperatorEquiv_symm_of (p : Operators q A) (n : Dual ℤ N) :
    (P).symm p (of (ofAdd n)) =
      ((q ^ weight (n v, n (o.transverse h m)) : Rˣ) : R) •
        (↑(p.X ^ n v * p.F ^ n (o.transverse h m)) : A) := by
  rw [rayOperatorEquiv_symm_apply, coordinateEquiv_of, Operators.lift_Z]
  simp only [Basis.characterCoordinates_apply, o.rayBasis_zero, o.rayBasis_one]

theorem apply_of_eq_ordered (a : T →ₐ[R] A) (n : Dual ℤ N) :
    a (of (ofAdd n)) =
      ((q ^ weight (n v, n (o.transverse h m)) : Rˣ) : R) •
        (↑(((P) a).X ^ n v * ((P) a).F ^ n (o.transverse h m)) : A) := by
  simpa only [Equiv.symm_apply_apply] using rayOperatorEquiv_symm_of o h q hm ((P) a) n

include hm in
/-- It suffices to compare actions on the degree-one and boundary characters. -/
theorem algHom_ext_of_ray {a b : T →ₐ[R] A}
    (hu : a (of (ofAdd m)) = b (of (ofAdd m)))
    (hb : a (of (ofAdd β)) = b (of (ofAdd β))) : a = b := by
  apply (P).injective
  apply Operators.ext <;> apply Units.ext
  · rw [rayOperatorEquiv_X, rayOperatorEquiv_X, hu]
  · rw [rayOperatorEquiv_F, rayOperatorEquiv_F, hb]

end QPainleve.IntegralTorus

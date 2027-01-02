/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.IntegralTwist
public import QPainleve.LinearAlgebra.Orientation.IntersectionForm
import TauCeti.LinearAlgebra.Dual.Basis

/-!
# Integral quantum torus of an oriented lattice

The boundary map sends a ray to its determinant character. Its inverse
identifies the negative determinant of characters m and n with the value
of n on the ray corresponding to m. Coordinates enter only in the comparison
with the integral twist in a positive basis.
-/

public noncomputable section

open Module Module.Basis Multiplicative TauCeti

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (h : finrank ℤ N = 2)

section

omit [Free ℤ N]

/-- Evaluation on a ray recovers the degree used in plane coordinates. -/
theorem degree_characterCoordinates (b : Basis (Fin 2) ℤ N) (v : N) (m : Dual ℤ N) :
    degree (b.repr v 0, b.repr v 1) (characterCoordinates b m) = m v := by
  simpa only [degree_apply, characterCoordinates_apply, Fin.sum_univ_two, mul_comm] using
    b.sum_repr_mul_apply m v

end

variable {b : Basis (Fin 2) ℤ N}

/-- The integral exponent of the product on the character lattice. -/
def orientedTwist (m n : Dual ℤ N) : ℤ :=
  (dualSkew o h m n - parity m - parity n + parity (m + n)) / 2

omit [Free ℤ N] in
theorem ε_characterCoordinates (b : Basis (Fin 2) ℤ N) (m : Dual ℤ N) :
    ε (characterCoordinates b m) = parity m := by
  rw [ε_eq_parity]
  exact parity_map (characterCoordinates b).toAddEquiv m

/-- The negative determinant of characters evaluates the second character
on the inverse image of the first under the boundary pairing. -/
theorem skew_characterCoordinates (hb : b.orientation = o) (m n : Dual ℤ N) :
    skew (characterCoordinates b m) (characterCoordinates b n) =
      dualSkew o h m n := by
  rw [dualSkew_apply]
  obtain ⟨v, rfl⟩ := (o.intersectionFormEquiv h).surjective m
  rw [LinearEquiv.symm_apply_apply, Orientation.intersectionFormEquiv_apply,
    characterCoordinates_boundary hb,
    skew_apply, ← degree_characterCoordinates b v n, degree_apply]
  ring

/-- Every positive basis computes the same exponent. -/
theorem orientedTwist_eq (hb : b.orientation = o) (m n : Dual ℤ N) :
    orientedTwist o h m n = twist (characterCoordinates b m) (characterCoordinates b n) := by
  classical
  rw [orientedTwist, twist_eq, ← map_add, skew_characterCoordinates o h hb,
    ε_characterCoordinates, ε_characterCoordinates, ε_characterCoordinates]

/-- Swapping two weights changes the oriented exponent by the intersection pairing. -/
theorem orientedTwist_comm (m n : Dual ℤ N) :
    orientedTwist o h m n = dualSkew o h m n + orientedTwist o h n m := by
  have := Module.finite_of_finrank_eq_succ h
  obtain ⟨e, he⟩ := o.exists_basis_orientation_eq ⟨finBasisOfFinrankEq ℤ N h⟩
  rw [orientedTwist_eq o h he, orientedTwist_eq o h he, twist_comm,
    skew_characterCoordinates o h he]

/-- The parity correction makes the numerator exactly divisible by two. -/
theorem twice_orientedTwist (m n : Dual ℤ N) :
    2 * orientedTwist o h m n = dualSkew o h m n -
      parity m - parity n + parity (m + n) := by
  have := Module.finite_of_finrank_eq_succ h
  obtain ⟨e, he⟩ := o.exists_basis_orientation_eq ⟨finBasisOfFinrankEq ℤ N h⟩
  rw [orientedTwist_eq o h he, twice_twist, ← map_add, skew_characterCoordinates o h he,
    ε_characterCoordinates, ε_characterCoordinates, ε_characterCoordinates]

@[simp] theorem orientedTwist_zero (m : Dual ℤ N) : orientedTwist o h m 0 = 0 := by
  have he := twice_orientedTwist o h m 0
  simp at he
  omega

@[simp] theorem zero_orientedTwist (m : Dual ℤ N) : orientedTwist o h 0 m = 0 := by
  have he := twice_orientedTwist o h 0 m
  simp at he
  omega

variable {R : Type*} [CommSemiring R] (q : Rˣ)

/-- The normalized factor on the character group of the oriented lattice. -/
def orientedFactor (m n : Multiplicative (Dual ℤ N)) : Rˣ :=
  q ^ orientedTwist o h m.toAdd n.toAdd

@[simp] theorem orientedFactor_apply (m n : Multiplicative (Dual ℤ N)) :
    orientedFactor o h q m n = q ^ orientedTwist o h m.toAdd n.toAdd := (rfl)

/-- The oriented factor set commutes with change of coefficients. -/
theorem algebraMap_orientedFactor (S : Type*) [CommSemiring S] [Algebra R S]
    (a b : Multiplicative (Dual ℤ N)) :
    algebraMap R S (orientedFactor o h q a b : R) =
      (orientedFactor o h (Units.map (algebraMap R S : R →* S) q) a b : S) := by
  rw [orientedFactor_apply, orientedFactor_apply, ← map_zpow]
  rfl

/-- Comparison of factor sets in a positive basis. -/
theorem orientedFactor_eq (hb : b.orientation = o) (m n : Multiplicative (Dual ℤ N)) :
    orientedFactor o h q m n =
      factor q (ofAdd (characterCoordinates b m.toAdd))
        (ofAdd (characterCoordinates b n.toAdd)) := by
  rw [orientedFactor, orientedTwist_eq o h hb, factor_apply]
  rfl

instance : IsFactorSet (orientedFactor o h q) := by
  have := Module.finite_of_finrank_eq_succ h
  obtain ⟨e, he⟩ := o.exists_basis_orientation_eq ⟨finBasisOfFinrankEq ℤ N h⟩
  let f := (AddEquiv.toMultiplicative (characterCoordinates e).toAddEquiv).toMonoidHom
  rw [show orientedFactor o h q = fun m n ↦ factor q (f m) (f n) from
    funext fun m ↦ funext (orientedFactor_eq o h q he m)]
  exact IsFactorSet.comp f (factor q)

/-- The integral quantum torus without a choice of positive basis. -/
abbrev OrientedTorus :=
  twistedMonoidAlgebra R (Multiplicative (Dual ℤ N)) (orientedFactor o h q)

/-- A positive basis identifies the intrinsic algebra with the plane model. -/
def coordinateEquiv (hb : b.orientation = o) :
    OrientedTorus o h q ≃ₐ[R] Torus q :=
  TwistedMonoidAlgebra.domCongr (AddEquiv.toMultiplicative (characterCoordinates b).toAddEquiv)
    (orientedFactor_eq o h q hb)

@[simp] theorem coordinateEquiv_of (hb : b.orientation = o) (m : Dual ℤ N) :
    coordinateEquiv o h q hb (TwistedMonoidAlgebra.of (ofAdd m)) =
      Z q (characterCoordinates b m) := by
  erw [coordinateEquiv, TwistedMonoidAlgebra.domCongr_of, Z_def]
  rfl

@[simp] theorem coordinateEquiv_symm_Z (hb : b.orientation = o) (p : ℤ × ℤ) :
    (coordinateEquiv o h q hb).symm (Z q p) =
      TwistedMonoidAlgebra.of (ofAdd ((characterCoordinates b).symm p)) := by
  rw [AlgEquiv.symm_apply_eq, coordinateEquiv_of, LinearEquiv.apply_symm_apply]

@[simp] theorem orientedTwist_neg (m : Dual ℤ N) :
    orientedTwist o h m (-m) = -parity m := by
  have := Module.finite_of_finrank_eq_succ h
  obtain ⟨e, he⟩ := o.exists_basis_orientation_eq ⟨finBasisOfFinrankEq ℤ N h⟩
  rw [orientedTwist_eq o h he, map_neg, twist_neg, ε_characterCoordinates]

open TwistedMonoidAlgebra

/-- Commutation of two characters expressed through the oriented pairing. -/
theorem oriented_comm (m n : Dual ℤ N) :
    (of (ofAdd m) : OrientedTorus o h q) * of (ofAdd n) =
      ((q ^ dualSkew o h m n : Rˣ) : R) •
        (of (ofAdd n) * of (ofAdd m)) := by
  rw [of_mul_of, of_mul_of, orientedFactor_apply, orientedFactor_apply, toAdd_ofAdd, toAdd_ofAdd,
    orientedTwist_comm o h m n, zpow_add, Units.val_mul, mul_smul, mul_comm (ofAdd m)]

/-- The boundary character acts with commutation exponent given by evaluation on the ray. -/
theorem oriented_boundary_mul (v : N) (m : Dual ℤ N) :
    (of (ofAdd (o.intersectionForm v)) : OrientedTorus o h q) * of (ofAdd m) =
      ((q ^ m v : Rˣ) : R) • (of (ofAdd m) * of (ofAdd (o.intersectionForm v))) := by
  rw [oriented_comm, dualSkew_apply, Orientation.intersectionFormEquiv_symm_intersectionForm]

variable {o q} {hN : finrank ℤ N = 2}

/-- Every character acts by a unit in any algebra representation of the oriented torus. -/
@[simp] theorem isUnit_map_ofAdd {A : Type*} [Semiring A] [Algebra R A]
    (ρ : OrientedTorus o hN q →ₐ[R] A) (m : Dual ℤ N) : IsUnit (ρ (of (ofAdd m))) :=
  (TwistedMonoidAlgebra.isUnit_of (α := orientedFactor o hN q) (ofAdd m)).map ρ

/-- Any two characters act as an operator pair. Their commutation parameter
is determined by their skew pairing, even when they do not form a basis. -/
def characterOperators {A : Type*} [Semiring A] [Algebra R A]
    (ρ : OrientedTorus o hN q →ₐ[R] A) (x m : Dual ℤ N) :
    Operators (q ^ dualSkew o hN m x) A where
  X := (isUnit_map_ofAdd ρ x).unit
  F := (isUnit_map_ofAdd ρ m).unit
  relation := by
    apply Units.ext
    have e := congrArg ρ (oriented_comm o hN q m x)
    rw [map_mul, map_smul, map_mul, Algebra.smul_def, ← mul_assoc] at e
    exact e

@[simp] theorem characterOperators_X {A : Type*} [Semiring A] [Algebra R A]
    (ρ : OrientedTorus o hN q →ₐ[R] A) (x m : Dual ℤ N) :
    ((characterOperators ρ x m).X : A) = ρ (of (ofAdd x)) := (rfl)

@[simp] theorem characterOperators_F {A : Type*} [Semiring A] [Algebra R A]
    (ρ : OrientedTorus o hN q →ₐ[R] A) (x m : Dual ℤ N) :
    ((characterOperators ρ x m).F : A) = ρ (of (ofAdd m)) := (rfl)

/-- Some pair of monomials commutes up to exactly the given unit, in
every algebra receiving the quantum torus. -/
theorem exists_twisted_monomials {A : Type*} [Semiring A] [Algebra R A]
    (ρ : OrientedTorus o hN q →ₐ[R] A) :
    ∃ a b : Dual ℤ N, ρ (of (ofAdd a)) * ρ (of (ofAdd b)) =
      (q : R) • (ρ (of (ofAdd b)) * ρ (of (ofAdd a))) := by
  have := Module.nontrivial_of_finrank_eq_succ hN
  obtain ⟨w, m, hm⟩ := Basis.exists_dual_eval_one ℤ N
  refine ⟨o.intersectionForm w, m, ?_⟩
  rw [← map_mul, oriented_boundary_mul, map_smul, map_mul, hm, zpow_one]

end QPainleve.IntegralTorus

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

open Module Multiplicative TauCeti

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (h : finrank ℤ N = 2)

section

omit [Free ℤ N]

/-- Character coordinates in the basis dual to a basis of rays. -/
def characterCoordinates (b : Basis (Fin 2) ℤ N) : Dual ℤ N ≃ₗ[ℤ] ℤ × ℤ :=
  b.dualBasis.equivFun.trans (LinearEquiv.finTwoArrow ℤ ℤ)

@[simp] theorem characterCoordinates_apply (b : Basis (Fin 2) ℤ N) (m : Dual ℤ N) :
    characterCoordinates b m = (m (b 0), m (b 1)) := by
  simp [characterCoordinates, LinearEquiv.finTwoArrow_apply, Basis.dualBasis_repr]

@[simp] theorem characterCoordinates_symm_apply_zero (b : Basis (Fin 2) ℤ N) (p : ℤ × ℤ) :
    (characterCoordinates b).symm p (b 0) = p.1 := by
  simpa only [characterCoordinates_apply] using
    congrArg Prod.fst ((characterCoordinates b).apply_symm_apply p)

@[simp] theorem characterCoordinates_symm_apply_one (b : Basis (Fin 2) ℤ N) (p : ℤ × ℤ) :
    (characterCoordinates b).symm p (b 1) = p.2 := by
  simpa only [characterCoordinates_apply] using
    congrArg Prod.snd ((characterCoordinates b).apply_symm_apply p)

variable {o} {b : Basis (Fin 2) ℤ N}

/-- The coordinates of the boundary character have the signs dictated by the orientation. -/
theorem characterCoordinates_boundary (hb : b.orientation = o) (v : N) :
    characterCoordinates b (o.intersectionForm v) = (-b.repr v 1, b.repr v 0) := by
  simp [o.intersectionForm_apply_of_orientation_eq hb]

/-- Evaluation on a ray recovers the degree used in plane coordinates. -/
theorem degree_characterCoordinates (b : Basis (Fin 2) ℤ N) (v : N) (m : Dual ℤ N) :
    degree (b.repr v 0, b.repr v 1) (characterCoordinates b m) = m v := by
  simpa only [degree_apply, characterCoordinates_apply, Fin.sum_univ_two, mul_comm] using
    b.sum_repr_mul_apply m v

end

variable {b : Basis (Fin 2) ℤ N}

open Classical in
/-- The integral exponent of the product on the character lattice. -/
def orientedTwist (m n : Dual ℤ N) : ℤ :=
  let parity (x : Dual ℤ N) : ℤ := if Even x then 0 else 1
  (n ((o.intersectionFormEquiv h).symm m) - parity m - parity n + parity (m + n)) / 2

omit [Free ℤ N] in
private theorem parity_coordinates (b : Basis (Fin 2) ℤ N) (m : Dual ℤ N) [Decidable (Even m)] :
    ε (characterCoordinates b m) = if Even m then 0 else 1 := by
  have he : ε (characterCoordinates b m) = 0 ↔ Even m := by
    rw [ε_eq_zero_iff]
    exact IsSquare.map_iff (a := ofAdd m) (AddEquiv.toMultiplicative
      (characterCoordinates b).toAddEquiv)
  rw [ε_def] at he ⊢
  split_ifs at * <;> simp_all

/-- The negative determinant of characters evaluates the second character
on the inverse image of the first under the boundary pairing. -/
theorem skew_characterCoordinates (hb : b.orientation = o) (m n : Dual ℤ N) :
    skew (characterCoordinates b m) (characterCoordinates b n) =
      n ((o.intersectionFormEquiv h).symm m) := by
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
    parity_coordinates, parity_coordinates, parity_coordinates]

open Classical in
/-- The parity correction makes the numerator exactly divisible by two. -/
theorem twice_orientedTwist (m n : Dual ℤ N) :
    2 * orientedTwist o h m n = n ((o.intersectionFormEquiv h).symm m) -
      (if Even m then 0 else 1) - (if Even n then 0 else 1) +
        (if Even (m + n) then 0 else 1) := by
  have := Module.finite_of_finrank_eq_succ h
  obtain ⟨e, he⟩ := o.exists_basis_orientation_eq ⟨finBasisOfFinrankEq ℤ N h⟩
  rw [orientedTwist_eq o h he, twice_twist, ← map_add, skew_characterCoordinates o h he,
    parity_coordinates, parity_coordinates, parity_coordinates]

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

open Classical in
@[simp] theorem orientedTwist_neg (m : Dual ℤ N) :
    orientedTwist o h m (-m) = -(if Even m then 0 else 1) := by
  have := Module.finite_of_finrank_eq_succ h
  obtain ⟨e, he⟩ := o.exists_basis_orientation_eq ⟨finBasisOfFinrankEq ℤ N h⟩
  rw [orientedTwist_eq o h he, map_neg, twist_neg, parity_coordinates]

open TwistedMonoidAlgebra

/-- Commutation of two characters expressed through the oriented pairing. -/
theorem oriented_comm (m n : Dual ℤ N) :
    (of (ofAdd m) : OrientedTorus o h q) * of (ofAdd n) =
      ((q ^ n ((o.intersectionFormEquiv h).symm m) : Rˣ) : R) •
        (of (ofAdd n) * of (ofAdd m)) := by
  have := Module.finite_of_finrank_eq_succ h
  obtain ⟨e, he⟩ := o.exists_basis_orientation_eq ⟨finBasisOfFinrankEq ℤ N h⟩
  apply (coordinateEquiv o h q he).injective
  rw [map_mul, map_smul, map_mul, coordinateEquiv_of, coordinateEquiv_of, Z_comm,
    skew_characterCoordinates o h he]

/-- The boundary character acts with commutation exponent given by evaluation on the ray. -/
theorem oriented_boundary_mul (v : N) (m : Dual ℤ N) :
    (of (ofAdd (o.intersectionForm v)) : OrientedTorus o h q) * of (ofAdd m) =
      ((q ^ m v : Rˣ) : R) • (of (ofAdd m) * of (ofAdd (o.intersectionForm v))) := by
  rw [oriented_comm, Orientation.intersectionFormEquiv_symm_intersectionForm]

end QPainleve.IntegralTorus

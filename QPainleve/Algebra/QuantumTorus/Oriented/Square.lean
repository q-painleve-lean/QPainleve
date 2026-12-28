/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Oriented.Basic
import QPainleve.Algebra.MonoidAlgebra.Twisted.Character

/-!
# Comparing the oriented integral twist with the alternating torus

On the dual lattice use the negative determinant, intrinsically given
by inverse boundary pairing followed by evaluation. A square root of the
parameter turns the parity correction into a coboundary.
-/

public noncomputable section

open Module Multiplicative TauCeti

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (h : finrank ℤ N = 2)

variable {R : Type*} [CommSemiring R] (q u : Rˣ) (hu : q = u ^ 2)
include hu in
/-- The factor on the dual lattice differs from the alternating factor
by the coboundary of the inverse parity power. -/
theorem oriented_square_coboundary (m n : Multiplicative (Dual ℤ N)) :
    orientedFactor o h q m n * u ^ (-parity (m * n).toAdd) =
      QuantumTorus.factorSet u (dualSkew o h) m n *
        (u ^ (-parity m.toAdd) * u ^ (-parity n.toAdd)) := by
  have := Module.finite_of_finrank_eq_succ h
  obtain ⟨b, hb⟩ := o.exists_basis_orientation_eq ⟨finBasisOfFinrankEq ℤ N h⟩
  rw [orientedFactor_eq o h q hb]
  simpa only [QuantumTorus.factorSet_apply, toAdd_mul, toAdd_ofAdd, dualSkew_apply, ← map_add,
    skew_characterCoordinates o h hb, ε_characterCoordinates] using
      square_coboundary q u hu (ofAdd (Basis.characterCoordinates b m.toAdd))
        (ofAdd (Basis.characterCoordinates b n.toAdd))

/-- The comparison does not require the coordinates of a positive basis. -/
def orientedSquareEquiv :
    OrientedTorus o h q ≃ₐ[R] QuantumTorus R (Dual ℤ N) u (dualSkew o h) :=
  TwistedMonoidAlgebra.equivOfCoboundary (QuantumTorus.factorSet u (dualSkew o h))
    (orientedFactor o h q) (fun m ↦ u ^ (-parity m.toAdd)) (oriented_square_coboundary o h q u hu)

@[simp] theorem orientedSquareEquiv_of (m : Dual ℤ N) :
    orientedSquareEquiv o h q u hu (TwistedMonoidAlgebra.of (ofAdd m)) =
      ((u ^ (-parity m) : Rˣ) : R) • QuantumTorus.monomial u (dualSkew o h) m := by
  simp only [orientedSquareEquiv, TwistedMonoidAlgebra.equivOfCoboundary_of, toAdd_ofAdd,
    QuantumTorus.monomial_def]

@[simp] theorem orientedSquareEquiv_symm_monomial (m : Dual ℤ N) :
    (orientedSquareEquiv o h q u hu).symm (QuantumTorus.monomial u (dualSkew o h) m) =
      ((u ^ parity m : Rˣ) : R) • TwistedMonoidAlgebra.of (ofAdd m) := by
  simp only [orientedSquareEquiv, QuantumTorus.monomial_def,
    TwistedMonoidAlgebra.equivOfCoboundary_symm_of, toAdd_ofAdd, zpow_neg, inv_inv]

end QPainleve.IntegralTorus

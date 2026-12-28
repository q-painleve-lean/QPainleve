/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Oriented.Square
public import TauCeti.Algebra.QuantumTorus.Map

/-!
# Coordinates for the square-root comparison
-/

public noncomputable section

open Module Module.Basis Multiplicative TauCeti

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (h : finrank ℤ N = 2) {b : Basis (Fin 2) ℤ N} (hb : b.orientation = o)
    {R : Type*} [CommSemiring R] (q u : Rˣ) (hu : q = u ^ 2)

/-- The alternating torus in the coordinates of a positive basis. -/
def skewCoordinateEquiv :
    QuantumTorus R (Dual ℤ N) u (dualSkew o h) ≃ₐ[R] QuantumTorus R (ℤ × ℤ) u skew :=
  QuantumTorus.mapLatticeEquiv u (characterCoordinates b).toAddEquiv
    (fun m n ↦ (skew_characterCoordinates o h hb m n).trans (dualSkew_apply o h m n).symm)

@[simp] theorem skewCoordinateEquiv_monomial (m : Dual ℤ N) :
    skewCoordinateEquiv o h hb u (QuantumTorus.monomial u (dualSkew o h) m) =
      QuantumTorus.monomial u skew (characterCoordinates b m) := by
  unfold skewCoordinateEquiv
  rw [QuantumTorus.mapLatticeEquiv_monomial]
  rfl

@[simp] theorem skewCoordinateEquiv_symm_monomial (p : ℤ × ℤ) :
    (skewCoordinateEquiv o h hb u).symm (QuantumTorus.monomial u skew p) =
      QuantumTorus.monomial u (dualSkew o h) ((characterCoordinates b).symm p) := by
  rw [AlgEquiv.symm_apply_eq, skewCoordinateEquiv_monomial, LinearEquiv.apply_symm_apply]

/-- Passing to positive coordinates before or after rescaling gives the same
map on arbitrary elements of the integral torus. -/
theorem orientedSquareEquiv_coordinate :
    (orientedSquareEquiv o h q u hu).trans (skewCoordinateEquiv o h hb u) =
      (coordinateEquiv o h q hb).trans (squareEquiv q u hu) := by
  classical
  apply AlgEquiv.coe_toAlgHom_injective
  apply TwistedMonoidAlgebra.algHom_ext
  intro m
  obtain ⟨m, rfl⟩ := ofAdd.surjective m
  simp only [AlgEquiv.toAlgHom_apply, AlgEquiv.trans_apply, orientedSquareEquiv_of, map_smul,
    skewCoordinateEquiv_monomial, coordinateEquiv_of, squareEquiv_Z, ε_characterCoordinates,
    parity_eq]

end QPainleve.IntegralTorus

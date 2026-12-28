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

/-- Passing to positive coordinates before or after rescaling gives the same
map on arbitrary elements of the integral torus. -/
theorem orientedSquareEquiv_coordinate :
    (orientedSquareEquiv o h q u hu).trans (QuantumTorus.mapLatticeEquiv u
      (characterCoordinates b).toAddEquiv
      (fun m n ↦ (skew_characterCoordinates o h hb m n).trans (dualSkew_apply o h m n).symm)) =
      (coordinateEquiv o h q hb).trans (squareEquiv q u hu) := by
  classical
  apply AlgEquiv.coe_toAlgHom_injective
  apply TwistedMonoidAlgebra.algHom_ext
  intro m
  obtain ⟨m, rfl⟩ := ofAdd.surjective m
  simp only [AlgEquiv.toAlgHom_apply, AlgEquiv.trans_apply, orientedSquareEquiv_of, map_smul,
    QuantumTorus.mapLatticeEquiv_monomial, coordinateEquiv_of, squareEquiv_Z,
    ε_characterCoordinates]
  rfl

end QPainleve.IntegralTorus

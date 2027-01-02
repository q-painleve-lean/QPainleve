/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Projection.Basic

/-! # The transverse coordinate in a positive basis -/

public section

open Module Module.Basis TauCeti

namespace QPainleve.IntegralTorus.Operators

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    (h : finrank ℤ N = 2) {b : Basis (Fin 2) ℤ N} (hb : b.orientation = o)
    {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {q : Rˣ}
    (B : Operators q A)

/-- In the representation given by a positive basis, the normalization
of the projection variable cancels the weight of the first monomial. -/
@[simp] theorem map_projectionX_coord_zero :
    Units.map (B.lift.comp (coordinateEquiv o h q hb).toAlgHom)
      (o.projectionX h q (b.coord 0)) = B.X := by
  apply Units.ext
  change B.lift (coordinateEquiv o h q hb (o.projectionX h q (b.coord 0)).val) = B.X.val
  rw [Orientation.coe_projectionX, map_smul, map_smul, coordinateEquiv_of, lift_Z]
  simp only [characterCoordinates_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), weight_x, zpow_neg_one, zpow_one,
    zpow_zero, mul_one]
  exact smul_inv_smul q _

end QPainleve.IntegralTorus.Operators

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Oriented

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

/-- The negative determinant on the dual lattice. -/
def dualSkew : LinearMap.BilinForm ℤ (Dual ℤ N) :=
  (Dual.eval ℤ N).comp (o.intersectionFormEquiv h).symm.toLinearMap

@[simp] theorem dualSkew_apply (m n : Dual ℤ N) :
    dualSkew o h m n = n ((o.intersectionFormEquiv h).symm m) := by rfl

/-- This form is alternating on characters. -/
theorem dualSkew_isAlt : (dualSkew o h).IsAlt := by
  intro m
  have he := orientedTwist_comm o h m m
  rw [dualSkew_apply]
  omega

variable {R : Type*} [CommSemiring R] (q u : Rˣ) (hu : q = u ^ 2)
open Classical in
/-- The correction is supported on weights that are nonzero modulo two. -/
def parity {M : Type*} [Add M] (m : M) : ℤ := if Even m then 0 else 1

theorem parity_eq {M : Type*} [Add M] (m : M) [Decidable (Even m)] :
    parity m = if Even m then 0 else 1 := by unfold parity; split_ifs <;> rfl

@[simp] theorem parity_of_even {M : Type*} [Add M] {m : M} (hm : Even m) :
    parity m = 0 := by simp [parity, hm]

@[simp] theorem parity_of_not_even {M : Type*} [Add M] {m : M} (hm : ¬ Even m) :
    parity m = 1 := by simp [parity, hm]

include hu in
/-- The factor on the dual lattice differs from the alternating factor
by the coboundary of the inverse parity power. -/
theorem oriented_square_coboundary (m n : Multiplicative (Dual ℤ N)) :
    orientedFactor o h q m n * u ^ (-parity (m * n).toAdd) =
      QuantumTorus.factorSet u (dualSkew o h) m n *
        (u ^ (-parity m.toAdd) * u ^ (-parity n.toAdd)) := by
  simp only [parity, orientedFactor_apply, QuantumTorus.factorSet_apply, dualSkew_apply, toAdd_mul,
    show q = u ^ (2 : ℤ) by simpa using hu, ← zpow_mul, ← zpow_add, twice_orientedTwist]
  congr 1
  omega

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
  apply (orientedSquareEquiv o h q u hu).injective
  simp [smul_smul, ← Units.val_mul]

end QPainleve.IntegralTorus

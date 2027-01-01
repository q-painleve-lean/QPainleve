/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Polynomial.Laurent.TensorProduct
public import QPainleve.Algebra.QuantumTorus.Projection.Basic
public import QPainleve.Algebra.QuantumTorus.WeightAction.BaseChange

/-! # The transverse Laurent action under scalar extension -/

public section

open Module LaurentPolynomial TauCeti
open scoped TensorProduct

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommSemiring R] {q : Rˣ}
    [AddCommMonoid M] [Module R M] (a : OrientedTorus o h q →ₐ[R] Module.End R M)
    (S : Type*) [CommSemiring S] [Algebra R S] (x : Dual ℤ N)

local notation "qS" => Units.map (algebraMap R S : R →* S) q

/-- Scalar extension respects the normalization of the projection variable. -/
theorem baseChangeAction_projectionX :
    baseChangeAction a S (o.projectionX h qS x) =
      (a (o.projectionX h q x)).baseChange S := by
  rw [Orientation.coe_projectionX, Orientation.coe_projectionX, map_smul, map_smul,
    baseChangeAction_of, LinearMap.baseChange_smul, Units.coe_map]
  exact algebraMap_smul S (q : R) _

/-- Scalar extension intertwines the transverse Laurent action on pure tensors.
No complementary character or primitivity is required. -/
theorem tmul_laurent_smul_projection (s : S) (p : R[T;T⁻¹]) (z : M) :
    letI := Module.compHom M
      (laurentEval (R := R) (Units.map a.toMonoidHom (o.projectionX h q x))).toRingHom
    letI := Module.compHom (S ⊗[R] M) (laurentEval (R := S)
      (Units.map (baseChangeAction a S).toMonoidHom (o.projectionX h qS x))).toRingHom
    s ⊗ₜ[R] (p • z) =
      AddMonoidAlgebra.mapRingHom ℤ (algebraMap R S) p • (s ⊗ₜ[R] z) := by
  let u := Units.map a.toMonoidHom (o.projectionX h q x)
  have he : Units.map (baseChangeAction a S).toMonoidHom (o.projectionX h qS x) =
      Units.map (Module.End.baseChangeHom R S M).toMonoidHom u :=
    Units.ext (baseChangeAction_projectionX a S x)
  rw [he]
  exact u.tmul_laurent_smul_of_baseChange s p z

end QPainleve.IntegralTorus

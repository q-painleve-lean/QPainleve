/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Basic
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

/-- On the two Laurent modules the coefficient map intertwines the
variable. No complementary character or primitivity is required. -/
theorem one_tmul_T_one_smul_projection (z : M) :
    letI := Module.compHom M
      (laurentEval (R := R) (Units.map a.toMonoidHom (o.projectionX h q x))).toRingHom
    letI := Module.compHom (S ⊗[R] M) (laurentEval (R := S)
      (Units.map (baseChangeAction a S).toMonoidHom (o.projectionX h qS x))).toRingHom
    (1 : S) ⊗ₜ[R] ((T 1 : R[T;T⁻¹]) • z) = (T 1 : S[T;T⁻¹]) • ((1 : S) ⊗ₜ[R] z) := by
  change _ ⊗ₜ[R] ((laurentEval (R := R)
    (Units.map a.toMonoidHom (o.projectionX h q x)) (T 1)) z) =
    (laurentEval (R := S)
      (Units.map (baseChangeAction a S).toMonoidHom (o.projectionX h qS x)) (T 1)) _
  rw [laurentEval_T_one, laurentEval_T_one]
  change _ ⊗ₜ[R] (a (o.projectionX h q x) z) = baseChangeAction a S (o.projectionX h qS x) _
  rw [baseChangeAction_projectionX, LinearMap.baseChange_tmul]

end QPainleve.IntegralTorus

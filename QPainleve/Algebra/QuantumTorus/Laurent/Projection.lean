/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Laurent.Basic
public import QPainleve.Algebra.QuantumTorus.Projection.Action

/-! # The transverse Laurent action in ray coordinates -/

public section

open scoped LaurentPolynomial
open Module LaurentPolynomial TauCeti

namespace QPainleve.IntegralTorus.Operators

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommSemiring R] {q : Rˣ}
    [AddCommMonoid M] [Module R M] (a : OrientedTorus o h q →ₐ[R] Module.End R M)
    {x y : Dual ℤ N} {w : N}

local notation "X₀" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X₀))
local notation "tower" => AlgHom.isScalarTower_compHom (laurentEval (R := R) X₀) (M := M)

/-- For the ray dual to the complement, the operator pair built from the
Laurent action recovers the original representation in ray coordinates. -/
theorem ofLaurentShift_projectionShift (hy : y (o.transverse h x) = 1)
    (hw : x w = 1) (he : o.intersectionForm w = y) :
    letI := act
    letI := tower
    ofLaurentShift (a.bijective_projectionShift hy) = rayOperatorEquiv o h q hw a := by
  let := act
  have := tower
  apply Operators.ext <;> apply Units.ext
  · erw [ofLaurentShift_X, rayOperatorEquiv_X]
    change laurentEval (R := R) X₀ (T 1) = _
    rw [laurentEval_T_one]
    change a (o.projectionX h q x).val = _
    rw [Orientation.coe_projectionX, map_smul]
  · rw [rayOperatorEquiv_F, he]
    exact LinearMap.ext fun u ↦
      (ofLaurentShift_F_apply (a.bijective_projectionShift hy) u).trans
        (a.projectionShift_apply hy u)

end QPainleve.IntegralTorus.Operators

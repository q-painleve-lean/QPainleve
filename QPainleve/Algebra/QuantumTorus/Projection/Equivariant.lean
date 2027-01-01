/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Projection.Basic
public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.Algebra.Algebra.Tower

/-! # The projection character acting on an equivariant ray -/

public section

open scoped Pointwise
open Module LaurentPolynomial TauCeti

namespace QPainleve.IntegralTorus

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    {q : Rˣ} {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {a : OrientedTorus o h q →ₐ[R] A}
    {v : N} {P : ℤ → Submodule R M}

/-- The normalized projection translates a ray filtration by its signed weight. -/
theorem projectionX_smul_step (he : IsRayEquivariant a v P)
    (x : Dual ℤ N) (n : ℤ) :
    Units.map a.toMonoidHom (o.projectionX h q x) • P n = P (n + x v) := by
  change a (o.projectionX h q x) • P n = _
  rw [o.coe_projectionX, map_smul, Algebra.smul_def, mul_smul,
    (isRayEquivariant_def _ _ _).mp he x n]
  exact Submodule.units_map_algebraMap_smul (A := A) q _

/-- The Laurent generator on a transverse module acts by the projected shift. -/
theorem T_smul_transverse_step (he : IsRayEquivariant a v P)
    (x : Dual ℤ N) (n : ℤ) :
    letI := Module.compHom M
      (laurentEval (R := R) (Units.map a.toMonoidHom (o.projectionX h q x))).toRingHom
    letI := AlgHom.isScalarTower_compHom
      (laurentEval (R := R) (Units.map a.toMonoidHom (o.projectionX h q x))) (M := M)
    (T 1 : R[T;T⁻¹]) • P n = P (n + x v) := by
  let X := Units.map a.toMonoidHom (o.projectionX h q x)
  let := Module.compHom M (laurentEval (R := R) X).toRingHom
  have := AlgHom.isScalarTower_compHom (laurentEval (R := R) X) (M := M)
  change laurentEval (R := R) X (T 1) • P n = _
  rw [laurentEval_T, zpow_one]
  exact projectionX_smul_step he x n

end QPainleve.IntegralTorus

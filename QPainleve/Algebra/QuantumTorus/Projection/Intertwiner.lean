/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Projection.Action
import QPainleve.Algebra.QuantumTorus.Ray.Intertwiner

/-! # Intertwiners in a transverse coordinate -/

public section

open Module Multiplicative LaurentPolynomial TauCeti TwistedMonoidAlgebra
open QPainleve.IntegralTorus Function

namespace AlgHom

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M M' : Type*} [CommSemiring R] {q : Rˣ}
    [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
    (a : OrientedTorus o h q →ₐ[R] Module.End R M)
    (b : OrientedTorus o h q →ₐ[R] Module.End R M') {x y : Dual ℤ N}
    (hy : y (o.transverse h x) = 1)

local notation "X" => Orientation.projectionX o h q x
local notation "act(" f "," V ")" => Module.compHom V
  (AlgHom.toRingHom (laurentEval (R := R)
    (Units.map (RingHom.toMonoidHom (AlgHom.toRingHom f)) X)))

/-- Intertwining every torus element is equivalent to Laurent linearity
and intertwining the semilinear shift for a complementary character. -/
theorem semiconj_iff_projectionShift (g : M →ₗ[R] M') :
    letI := act(a,M)
    letI := act(b,M')
    (∀ z, Semiconj g (a z) (b z)) ↔
      (∀ (p : R[T;T⁻¹]) m, g (p • m) = p • g m) ∧
        Semiconj g (a.projectionShift hy) (b.projectionShift hy) := by
  let := act(a,M)
  let := act(b,M')
  simp only [Semiconj, projectionShift_apply]
  constructor
  · intro hg
    refine ⟨fun p m ↦ ?_, hg (of (ofAdd y))⟩
    change g (laurentEval (R := R) (Units.map a.toMonoidHom X) p m) =
      laurentEval (R := R) (Units.map b.toMonoidHom X) p (g m)
    erw [← comp_laurentEval a X, ← comp_laurentEval b X]
    exact hg _ _
  · rintro ⟨hX, hF⟩
    obtain ⟨w, hw, he⟩ := o.exists_apply_eq_one_and_intersectionForm_eq h hy
    apply (intertwines_iff_ray a b g hw).mpr
    rw [he]
    refine ⟨fun m ↦ ?_, hF⟩
    have e := hX (T 1) m
    change g (laurentEval (R := R) (Units.map a.toMonoidHom X) (T 1) m) =
      laurentEval (R := R) (Units.map b.toMonoidHom X) (T 1) (g m) at e
    rw [laurentEval_T_one, laurentEval_T_one] at e
    change g (a (X : OrientedTorus o h q) m) = b (X : OrientedTorus o h q) (g m) at e
    rw [Orientation.coe_projectionX, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul] at e
    exact q.isUnit.isSMulRegular M' e

end AlgHom

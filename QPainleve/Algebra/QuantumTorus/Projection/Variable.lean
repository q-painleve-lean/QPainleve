/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Projection.Equivariant
public import QPainleve.Algebra.QuantumTorus.Projection.BaseChange

/-! # The transverse Laurent variable under scalar extension -/

public section

open Module LaurentPolynomial TensorProduct TauCeti

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommSemiring R] {q : Rˣ}
    [AddCommMonoid M] [Module R M] (a : OrientedTorus o h q →ₐ[R] Module.End R M)
    (S : Type*) [CommSemiring S] [Algebra R S] (x : Dual ℤ N)

local notation "qS" => Units.map (algebraMap R S : R →* S) q
local notation "X(" r ")" => Orientation.projectionX o h r x

local notation "act(" A "," B "," f "," r ")" => Module.compHom B
  (AlgHom.toRingHom (laurentEval (R := A)
    (Units.map (RingHom.toMonoidHom (AlgHom.toRingHom f)) X(r))))

/-- The coefficient map for the transverse module commutes with the
variable. This needs neither a complement nor primitivity. -/
theorem one_tmul_T_one_smul_projectionX (m : M) :
    letI := act(R,M,a,q)
    letI := act(S,S ⊗[R] M,baseChangeAction a S,qS)
    (1 : S) ⊗ₜ[R] ((T 1 : R[T;T⁻¹]) • m) = (T 1 : S[T;T⁻¹]) • ((1 : S) ⊗ₜ[R] m) := by
  have H := tmul_laurent_smul_projection a S x 1 (T 1) m
  rw [mapRingHom_T] at H
  exact H

end QPainleve.IntegralTorus

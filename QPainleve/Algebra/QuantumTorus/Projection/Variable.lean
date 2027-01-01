/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Projection.Equivariant
public import QPainleve.Algebra.QuantumTorus.WeightAction.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Map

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

/-- The transverse generator acts on the extended module by scalar extension
of the original operator. -/
theorem T_one_smul_baseChange_projectionX (z : S ⊗[R] M) :
    letI := act(S,S ⊗[R] M,baseChangeAction a S,qS)
    (T 1 : S[T;T⁻¹]) • z = (a X(q)).baseChange S z := by
  change laurentEval (R := S) (Units.map (baseChangeAction a S).toMonoidHom X(qS)) (T 1) z = _
  rw [laurentEval_T_one]
  change baseChangeAction a S X(qS) z = _
  rw [Orientation.coe_projectionX, Orientation.coe_projectionX, map_smul, map_smul,
    baseChangeAction_of, LinearMap.baseChange_smul, ← algebraMap_smul S (q : R)]
  rfl

/-- The coefficient map for the transverse module commutes with the
variable. This needs neither a complement nor primitivity. -/
theorem one_tmul_T_one_smul_projectionX (m : M) :
    letI := act(R,M,a,q)
    letI := act(S,S ⊗[R] M,baseChangeAction a S,qS)
    (1 : S) ⊗ₜ[R] ((T 1 : R[T;T⁻¹]) • m) = (T 1 : S[T;T⁻¹]) • ((1 : S) ⊗ₜ[R] m) := by
  let := act(S,S ⊗[R] M,baseChangeAction a S,qS)
  rw [T_one_smul_baseChange_projectionX, LinearMap.baseChange_tmul]
  change (1 : S) ⊗ₜ[R] laurentEval (R := R) (Units.map a.toMonoidHom X(q)) (T 1) m = _
  rw [laurentEval_T_one]
  rfl

/-- Changing the coefficient factor of the tensor product commutes with the transverse
variable. This works even for a linear map on the coefficients. -/
theorem rTensor_T_one_smul_projectionX {A B : Type*} [CommSemiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [Module B S] [IsScalarTower R B S]
    [Module B A] [IsScalarTower R B A] (f : S →ₗ[B] A) (z : S ⊗[R] M) :
    letI := act(S,S ⊗[R] M,baseChangeAction a S,qS)
    letI := act(A,A ⊗[R] M,baseChangeAction a A,Units.map (algebraMap R A : R →* A) q)
    let g := AlgebraTensorModule.rTensor R M f
    g ((T 1 : S[T;T⁻¹]) • z) = (T 1 : A[T;T⁻¹]) • g z := by
  let := act(S,S ⊗[R] M,baseChangeAction a S,qS)
  let := act(A,A ⊗[R] M,baseChangeAction a A,Units.map (algebraMap R A : R →* A) q)
  dsimp only
  rw [T_one_smul_baseChange_projectionX, T_one_smul_baseChange_projectionX]
  exact LinearMap.congr_fun (AlgebraTensorModule.rTensor_comp_lTensor_comm f (a X(q))) z

end QPainleve.IntegralTorus

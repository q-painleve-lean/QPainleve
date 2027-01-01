/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.Algebra.Algebra.Tower

/-! # Scalar extension of Laurent actions on pure tensors -/

public section

open Module LaurentPolynomial TauCeti
open scoped TensorProduct

namespace Units

/-- Extending an invertible operator intertwines all Laurent scalars on pure tensors.
The target action is induced by scalar extension of the given unit. -/
theorem tmul_laurent_smul_of_baseChange {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {S : Type*} [CommSemiring S] [Algebra R S]
    (u : (Module.End R M)ˣ) (s : S) (p : R[T;T⁻¹]) (z : M) :
    let v := Units.map (Module.End.baseChangeHom R S M).toMonoidHom u
    letI := Module.compHom M (laurentEval (R := R) u).toRingHom
    letI := Module.compHom (S ⊗[R] M) (laurentEval (R := S) v).toRingHom
    s ⊗ₜ[R] (p • z) = AddMonoidAlgebra.mapRingHom ℤ (algebraMap R S) p • (s ⊗ₜ[R] z) := by
  let v := Units.map (Module.End.baseChangeHom R S M).toMonoidHom u
  let := Module.compHom M (laurentEval (R := R) u).toRingHom
  have := (laurentEval (R := R) u).isScalarTower_compHom (M := M)
  let φ := ((laurentEval (R := S) v).restrictScalars R).comp
    (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId R S))
  refine (TensorProduct.mk R S M s).map_smul_of_map_T_one_smul φ (fun y ↦ ?_) p z
  change s ⊗ₜ[R] (laurentEval (R := R) u (T 1) y) = laurentEval (R := S) v
    (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId R S) (T 1)) (s ⊗ₜ[R] y)
  rw [mapAlgHom_T, laurentEval_T_one, laurentEval_T_one]
  exact (LinearMap.baseChange_tmul u.val s y).symm

end Units

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Eigenspace.RestrictScalars
public import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.LinearAlgebra.Eigenspace.Transport

/-! # Scalar eigenvalues on fibres of modules of finite type -/

public section

open TensorProduct

namespace Module.End

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Each algebra element has finitely many scalar eigenvalues on a
field fibre that is Noetherian over the fibre algebra. No finiteness
over the coefficient ring is required. -/
theorem finite_hasEigenvalue_baseChange_lsmul (K : Type*) [Field K] [Algebra R K]
    [IsNoetherian (A ⊗[R] K) ((A ⊗[R] K) ⊗[A] M)] (a : A) :
    {c | HasEigenvalue ((Algebra.lsmul R R M a).baseChange K) c}.Finite := by
  let B := A ⊗[R] K
  let N := B ⊗[A] M
  let b := algebraMap A B a
  let T := Algebra.lsmul B B N b
  have hf := (TensorProduct.isBaseChange A M B).restrictScalars_of_isPushout
    (R := R) (R' := K)
  refine (finite_hasEigenvalue_restrictScalars K T).subset fun c hc ↦ ?_
  refine (TauCeti.hasEigenvalue_iff_of_intertwine
    (e := hf.equiv) (f := (Algebra.lsmul R R M a).baseChange K)
    (g := T.restrictScalars K) ?_ c).mp hc
  exact hf.equiv_baseChange_lsmul (b' := b) fun x ↦ by
    rw [show b = algebraMap A B a from rfl, algebraMap_smul B,
      LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, map_smul]

end Module.End

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-! # Base change of rectangular matrix evaluations -/

public noncomputable section

open TensorProduct

namespace LinearMap

universe u v

variable {R : Type u} [CommSemiring R] {M n : Type*} [AddCommMonoid M] [Module R M]
    {σ : Type v} {S : Type*} [CommSemiring S] [Algebra R S]

variable {m : Type*}

/-- Extend the domain by tensor product and the entries in the target by the algebra map. -/
def matrixBaseChange (S : Type*) [CommSemiring S] [Algebra R S] (E : M →ₗ[R] Matrix m n R) :
    S ⊗[R] M →ₗ[S] Matrix m n S :=
  ((Algebra.linearMap R S).mapMatrix.comp E).liftBaseChange S

theorem matrixBaseChange_def (E : M →ₗ[R] Matrix m n R) :
    E.matrixBaseChange S = ((Algebra.linearMap R S).mapMatrix.comp E).liftBaseChange S := by rfl

@[simp]
theorem matrixBaseChange_tmul (E : M →ₗ[R] Matrix m n R) (s : S) (x : M) :
    E.matrixBaseChange S (s ⊗ₜ[R] x) = s • (E x).map (algebraMap R S) := by
  rw [matrixBaseChange, liftBaseChange_tmul]
  rfl

/-- Under any base change the image is spanned by the evaluations of generators. -/
theorem range_matrixBaseChange (S : Type*) [CommSemiring S] [Algebra R S]
    (E : M →ₗ[R] Matrix m n R) {v : σ → M} (hv : Submodule.span R (Set.range v) = ⊤) :
    range (E.matrixBaseChange S) =
      Submodule.span S (Set.range fun i ↦ (E (v i)).map (algebraMap R S)) := by
  rw [range_eq_map, ← TauCeti.span_one_tmul_eq_top (A := S) hv, Submodule.map_span,
    ← Set.range_comp]
  simp only [Function.comp_def, matrixBaseChange_tmul, one_smul]

end LinearMap

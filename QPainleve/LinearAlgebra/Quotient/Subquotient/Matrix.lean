/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Pi
public import Mathlib.Data.Matrix.Basic
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.Data.Matrix.Basic

/-!
# Entrywise subquotients of matrices
-/

public noncomputable section

open TauCeti

namespace Submodule.Subquotient

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (m n : Type*) (p q : Submodule R M)

/-- Taking a subquotient of entrywise submodules amounts to taking the
subquotient in each entry, with no finiteness assumption on the indices. -/
def matrixEquiv :
    (p.matrix (m := m) (n := n)).Subquotient q.matrix ≃ₗ[R] (m → n → p.Subquotient q) := by
  let f := (curryMatrixLinearEquiv R (V := M) m n).symm
  let P (p : Submodule R M) := Submodule.pi Set.univ (fun _ : m × n ↦ p)
  have he (r : Submodule R M) : r.matrix = (P r).comap f.toLinearMap := by
    ext X
    simp only [Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, forall_true_left,
      LinearEquiv.coe_toLinearMap, curryMatrixLinearEquiv_symm_apply, Prod.forall,
      Function.uncurry, f, P]
    rfl
  exact (Submodule.subquotientEquivOfEq _ _ _ _ (he q) (he p)).trans <|
    (f.toLinearMap.comapSubquotientEquivOfSurjective f.surjective (P q) (P p)).trans <|
      (piEquiv (fun _ : m × n ↦ p) (fun _ ↦ q)).trans
        (LinearEquiv.curry R _ _ _)

/-- The entry at each index pair is represented by that entry of the original matrix. -/
@[simp] theorem matrixEquiv_mk (X : p.matrix (m := m) (n := n)) (i : m) (j : n) :
    matrixEquiv m n p q (Quotient.mk X) i j =
      Quotient.mk (⟨X.val i j, X.property i j⟩ : p) := by
  simp only [matrixEquiv, LinearEquiv.trans_apply, Submodule.subquotientEquivOfEq_mk,
    LinearMap.comapSubquotientEquivOfSurjective_apply, LinearEquiv.coe_curry,
    Function.curry_apply]
  erw [piEquiv_mk]
  congr 1
  apply Subtype.ext
  simp [Function.uncurry]

end Submodule.Subquotient

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import Mathlib.Data.Matrix.Basic

/-!
# Entrywise subquotients of matrices
-/

public noncomputable section

namespace Submodule.Subquotient

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (m n : Type*) (p q : Submodule R M)

/-- Taking a subquotient of entrywise submodules amounts to taking the
subquotient in each entry, with no finiteness assumption on the indices. -/
def matrixEquiv :
    (p.matrix (m := m) (n := n)).Subquotient q.matrix ≃ₗ[R] (m → n → p.Subquotient q) := by
  let e : (p.matrix (m := m) (n := n)).Subquotient q.matrix →ₗ[R] (m → n → p.Subquotient q) :=
    LinearMap.pi fun i ↦ LinearMap.pi fun j ↦
      map (Matrix.entryLinearMap R M i j) (fun _ hx ↦ hx i j) (fun _ hx ↦ hx i j)
  refine LinearEquiv.ofBijective e ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ x
    rw [mk_eq_zero_iff]
    intro i j
    exact (mk_eq_zero_iff (q := q) (⟨x.val i j, x.property i j⟩ : p)).mp
      (by
        have h := congrFun (congrFun hx i) j
        simp only [e, LinearMap.pi_apply, Pi.zero_apply] at h
        erw [map_mk] at h
        exact h)
  · intro y
    choose X hX using fun i j ↦ Quotient.mk_surjective (q.comap p.subtype) (y i j)
    exact ⟨Quotient.mk (⟨Matrix.of fun i j ↦ (X i j).val, fun i j ↦ (X i j).property⟩ :
      p.matrix (m := m) (n := n)), funext fun i ↦ funext fun j ↦ by
        simp only [e, LinearMap.pi_apply]
        erw [map_mk]
        exact hX i j⟩

theorem matrixEquiv_mk (X : p.matrix (m := m) (n := n)) (i : m) (j : n) :
    matrixEquiv m n p q (Quotient.mk X) i j =
      Quotient.mk (⟨X.val i j, X.property i j⟩ : p) := by
  unfold matrixEquiv
  erw [LinearEquiv.ofBijective_apply, LinearMap.pi_apply, LinearMap.pi_apply]
  erw [map_mk]
  rfl

end Submodule.Subquotient

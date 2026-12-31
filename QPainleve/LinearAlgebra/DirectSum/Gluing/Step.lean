/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Cut
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.LinearAlgebra.Submodule.Quotient

/-! # The subquotient obtained by adding a vertex to a gluing -/

public noncomputable section

open scoped DirectSum
open LinearMap

namespace DirectSum

variable {R : Type*} [Ring R] {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : V → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    {K : E → Type*} [∀ e, AddCommGroup (K e)] [∀ e, Module R (K e)]
    (s t : E → V) (l : ∀ e, K e →ₗ[R] H (s e)) (r : ∀ e, K e →ₗ[R] H (t e))

namespace Gluing

open Submodule

local notation "P" => vertexSpan H s t l r
local notation "ι" => vertex H s t l r

variable (S : Set V) (i : V)

theorem vertexSpan_insert : P (insert i S) = P S ⊔ (ι i).range := by
  rw [← Set.singleton_union, vertexSpan_union, vertexSpan_singleton, sup_comm]

variable {U : Submodule R (H i)}

/-- Adding a vertex gives its quotient by the inverse image of the previous span. -/
def quotientEquivVertexSpanInsert (hU : (P S).comap (ι i) = U) :
    (H i ⧸ U) ≃ₗ[R] (P (insert i S)).Subquotient (P S) :=
  (Submodule.quotEquivOfEq U ((P S).comap (ι i)) hU.symm) ≪≫ₗ
    (P S).quotientComapEquivSupQuotient (ι i) ≪≫ₗ
    subquotientEquivOfEq (P S) _ (P S) _ rfl (vertexSpan_insert H s t l r S i).symm

@[simp] theorem quotientEquivVertexSpanInsert_mk (hU : (P S).comap (ι i) = U)
    (x : H i) :
    quotientEquivVertexSpanInsert H s t l r S i hU (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨ι i x,
        range_vertex_le_vertexSpan H s t l r (Set.mem_insert i S)
        (mem_range_self _ _)⟩ : P (insert i S)) := by
  erw [quotientEquivVertexSpanInsert, LinearEquiv.trans_apply]
  simp only [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    quotientComapEquivSupQuotient_apply_mk]
  erw [subquotientEquivOfEq_mk]

end Gluing

end DirectSum

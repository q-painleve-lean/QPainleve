/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Basic

/-! # Evaluation on representatives for maps preserving the vertex modules -/

public section

open LinearMap
open scoped DirectSum

namespace QPainleve.DirectSum.Gluing

variable {R S : Type*} [Ring R] [Ring S] [SMul R S]
    {V E F : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq F]
    {H : V → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    {K : E → Type*} [∀ e, AddCommGroup (K e)] [∀ e, Module R (K e)]
    {s t : E → V} {l : ∀ e, K e →ₗ[R] H (s e)} {r : ∀ e, K e →ₗ[R] H (t e)}
    {T : V → Type*} [∀ i, AddCommGroup (T i)] [∀ i, Module S (T i)]
    [∀ i, Module R (T i)] [∀ i, IsScalarTower R S (T i)]
    {J : F → Type*} [∀ e, AddCommGroup (J e)] [∀ e, Module S (J e)]
    {a b : F → V} {p : ∀ e, J e →ₗ[S] T (a e)} {q : ∀ e, J e →ₗ[S] T (b e)}

/-- If a map acts vertex by vertex, its value on any representative is
given by applying those maps componentwise. The edge sets may differ. -/
theorem map_mk_eq_mk_lmap (g : Gluing H s t l r →ₗ[R] Gluing T a b p q)
    (f : ∀ i, H i →ₗ[R] T i)
    (h : ∀ i x, g (vertex H s t l r i x) = vertex T a b p q i (f i x))
    (z : ⨁ i, H i) :
    g (Submodule.Quotient.mk z) = Submodule.Quotient.mk (_root_.DirectSum.lmap f z) := by
  have he : g.comp (gluingBoundary H s t l r).range.mkQ =
      ((gluingBoundary T a b p q).range.mkQ.restrictScalars R).comp
        (_root_.DirectSum.lmap f) := by
    apply _root_.DirectSum.linearMap_ext R
    intro i
    apply LinearMap.ext
    intro x
    simp only [comp_apply, mkQ_lof, restrictScalars_apply, _root_.DirectSum.lmap_lof, h]
    erw [mkQ_lof T a b p q]
  exact DFunLike.congr_fun he z

end QPainleve.DirectSum.Gluing

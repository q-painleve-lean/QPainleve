/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Sections

/-! # Transport of sections along equalities of module sheaves -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Transporting a linear parametrization of sections back along an equality
of sheaves is undone by the induced map on sections. -/
theorem eqToHom_app_apply (R : Type*) [Semiring R] {X : Scheme.{u}}
    (U : X.Opens) [∀ M : X.Modules, Module R Γ(M, U)] {M N : X.Modules} (e : M = N)
    {V : Type*} [AddCommMonoid V] [Module R V]
    (φ : V ≃ₗ[R] Γ(N, U)) (v : V) :
    (eqToHom e).app U ((e.symm ▸ φ : V ≃ₗ[R] Γ(M, U)) v) = φ v := by
  subst M
  rfl

end AlgebraicGeometry.Scheme.Modules

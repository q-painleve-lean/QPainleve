/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Characteristic polynomials under semilinear transport

Transporting an endomorphism across a semilinear equivalence applies the
coefficient homomorphism to its characteristic polynomial.
-/

public section

open Module

variable {K L V W : Type*} [CommRing K] [CommRing L] [AddCommGroup V] [AddCommGroup W]
  [Module K V] [Module L W] [Module.Finite K V] [Module.Finite L W]
  [Module.Free K V] [Module.Free L W]
  {σ : K →+* L} {σ' : L →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

/-- Characteristic polynomials are functorial for semilinear intertwining
equivalences, including equivalences of the coefficient rings. -/
theorem Function.Semiconj.charpoly_map_of_semilinear
    {e : V ≃ₛₗ[σ] W} {f : End K V} {g : End L W}
    (h : Function.Semiconj e f g) : f.charpoly.map σ = g.charpoly := by
  classical
  let b := Module.Free.chooseBasis K V
  have he : (LinearMap.toMatrix b b f).map σ =
      LinearMap.toMatrix (b.mapₛₗ e) (b.mapₛₗ e) g := by
    ext i j
    rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      Basis.mapₛₗ_repr, Basis.mapₛₗ_apply, ← h, e.symm_apply_apply]
  rw [← f.charpoly_toMatrix b, ← Matrix.charpoly_map, he, LinearMap.charpoly_toMatrix]

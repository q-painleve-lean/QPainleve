/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.CharacterTorus.RootPowers
public import QPainleve.Geometry.Toric.Algebraic.Surface.RelationNorm.Transport

/-!
# Root period conditions under a lattice isomorphism

The signed period character only uses the labelled coefficients of a relation.
An isometry that fixes them preserves every exclusion over the coefficient ring.
-/

public section

open Multiplicative TauCeti.SplitTorus

namespace QPainleve.Toric

variable {N N' ι : Type*} [AddCommGroup N] [AddCommGroup N'] [Fintype ι]
  (b : Module.Basis (Fin 2) ℤ N) (v : ι → N)
  (e : N ≃ₗ[ℤ] N') (c : Module.Basis (Fin 2) ℤ N')
  {R : Type*} [CommRing R] (t : ι → Rˣ) (q : Rˣ)

/-- The root exclusion condition is invariant under every integral charge
coordinate change, including the reflection used by duality. -/
theorem avoidsRootPowers_comp_linearEquiv_iff :
    AvoidsRootPowers c (e ∘ v) t q ↔ AvoidsRootPowers b v t q := by
  have hs : Function.Surjective (relationNormEquiv b v e c) :=
    (relationNormEquiv b v e c).toEquiv.surjective
  rw [avoidsRootPowers_iff, avoidsRootPowers_iff, hs.forall]
  simp only [QuadraticMap.IsometryEquiv.map_app, periodMap_apply, toAdd_ofAdd,
    relationNormEquiv_apply]

end QPainleve.Toric

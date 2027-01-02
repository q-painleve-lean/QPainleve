/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import Mathlib.Algebra.Module.LinearMap.Index
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic

/-! # The index of a two-term presentation of cohomology -/

public section

open LinearMap AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] (E : X.Modules) [E.IsFinitePresentation]
    {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- A map presenting the first two cohomology groups of a coherent sheaf
on a proper scheme has finite defects. Its index gives the Euler
characteristic truncated below degree two. Neither term need be finite. -/
theorem finite_and_index_eq_eulerCharBelow_of_equiv (f : M →ₗ[k] N)
    (e : Cohomology E 0 ≃ₗ[k] ker f) (g : (N ⧸ range f) ≃ₗ[k] Cohomology E 1) :
    Module.Finite k (ker f) ∧ Module.Finite k (N ⧸ range f) ∧
      f.index = eulerCharBelow k X E 2 := by
  have := finite_cohomology_of_isProper k E 0
  have := finite_cohomology_of_isProper k E 1
  refine ⟨Module.Finite.equiv e, Module.Finite.equiv g.symm, ?_⟩
  rw [index_eq_finrank_sub, eulerCharBelow_two, e.finrank_eq, g.finrank_eq]

end TauCeti.AlgebraicGeometry.Scheme.Modules

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.LinearAlgebra.Prod

/-! # Lines and intersections of graphs -/

public section

namespace LinearMap

variable {R : Type*} [Semiring R] {M : Type*} [AddCommMonoid M] [Module R M]

/-- A graph with source the scalar ring is a line with a normalized generator. -/
theorem graph_eq_span_one (f : R →ₗ[R] M) : f.graph = R ∙ ((1 : R), f 1) := by
  rw [graph_eq_range_prod, ← range_toSpanSingleton]
  congr 1
  apply LinearMap.ext_ring
  simp

/-- The graph of the map sending one to x is the line of slope x. -/
theorem graph_toSpanSingleton (x : M) :
    (toSpanSingleton R M x).graph = R ∙ ((1 : R), x) := by
  rw [graph_eq_span_one]
  simp

variable {N : Type*} [AddCommMonoid N] [Module R N]

/-- The intersection is the graph restricted to the equalizer. -/
theorem graph_inf_graph (f g : M →ₗ[R] N) :
    f.graph ⊓ g.graph = (eqLocus f g).map (LinearMap.id.prod f) := by
  rw [graph_eq_range_prod f]
  exact (Submodule.map_comap_eq (LinearMap.id.prod f) g.graph).symm

end LinearMap

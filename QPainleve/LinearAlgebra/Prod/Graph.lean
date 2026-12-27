/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Span.Basic

/-! # Lines and intersections of graphs -/

public section

namespace LinearMap

variable {R : Type*} [Semiring R] {M : Type*} [AddCommMonoid M] [Module R M]

/-- A graph with source the scalar ring is a line with a normalized generator. -/
theorem graph_eq_span_one (f : R →ₗ[R] M) : f.graph = R ∙ ((1 : R), f 1) := by
  ext ⟨x, y⟩
  rw [mem_graph_iff, Submodule.mem_span_singleton]
  constructor
  · intro h
    exact ⟨x, Prod.ext (mul_one x) (by simpa [← map_smul] using h.symm)⟩
  · rintro ⟨a, h⟩
    rw [← h]
    simp [← map_smul]

/-- The graph of the map sending one to x is the line of slope x. -/
@[simp] theorem graph_toSpanSingleton (x : M) :
    (toSpanSingleton R M x).graph = R ∙ ((1 : R), x) := by
  rw [graph_eq_span_one]
  simp

variable {N : Type*} [AddCommMonoid N] [Module R N]

/-- The intersection is the graph restricted to the equalizer. -/
theorem graph_inf_graph (f g : M →ₗ[R] N) :
    f.graph ⊓ g.graph = (eqLocus f g).map (LinearMap.id.prod f) := by
  ext ⟨x, y⟩
  simp only [Submodule.mem_inf, mem_graph_iff, Submodule.mem_map, mem_eqLocus,
    LinearMap.prod_apply]
  exact ⟨fun h ↦ ⟨x, h.1.symm.trans h.2, Prod.ext rfl h.1.symm⟩, by
    rintro ⟨z, hz, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨rfl, hz⟩⟩

end LinearMap

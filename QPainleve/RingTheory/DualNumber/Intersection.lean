/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Graph
public import TauCeti.Algebra.DualNumber.Basic

/-!
# Reduction of two intersecting lines over the dual numbers

The lines through (1, 0) and (1, ε) have a common complement. The image
of their intersection under reduction is zero, while the two reduced
lines coincide and still have rank one.
-/

public section

open scoped TensorProduct DualNumber
open LinearMap Submodule


namespace DualNumber

variable {R : Type*} [CommRing R]

private theorem span_pair (t : R[ε]) :
    R[ε] ∙ ((1 : R[ε]), t) = (toSpanSingleton R[ε] R[ε] t).graph := by
  rw [graph_eq_span_one]
  simp

/-- The two lines of slopes t and t+ε meet in ε times the first line. -/
theorem inf_line_add_eps (t : R[ε]) :
    R[ε] ∙ ((1 : R[ε]), t + ε) ⊓ R[ε] ∙ ((1 : R[ε]), t) =
      R[ε] ∙ ((ε : R[ε]), ε * t) := by
  have hk := (TauCeti.dualNumber_mul_eps_exact (R := R)).linearMap_ker_eq.trans
    (LinearMap.range_toSpanSingleton _)
  rw [span_pair, span_pair, graph_inf_graph, toSpanSingleton_add, add_sub_cancel_left, hk,
    Submodule.map_span, Set.image_singleton]
  simp

variable {A : Type*} [Semiring A] [Algebra R[ε] A]

/-- If ε vanishes in the target, the old intersection maps to zero. -/
theorem baseChange_inf_line_add_eps (t : R[ε]) (h : algebraMap R[ε] A ε = 0) :
    (R[ε] ∙ ((1 : R[ε]), t + ε) ⊓ R[ε] ∙ ((1 : R[ε]), t)).baseChange A = ⊥ := by
  rw [inf_line_add_eps]
  simpa using baseChange_span_smul_eq_bot A h ((1 : R[ε]), t)

/-- The two extended lines coincide after killing ε. -/
theorem baseChange_line_add_eps (t : R[ε]) (h : algebraMap R[ε] A ε = 0) :
    (R[ε] ∙ ((1 : R[ε]), t + ε)).baseChange A = (R[ε] ∙ ((1 : R[ε]), t)).baseChange A := by
  rw [span_pair, span_pair]
  apply baseChange_graph_eq
  have he : toSpanSingleton R[ε] R[ε] ε = (ε : R[ε]) • toSpanSingleton R[ε] R[ε] 1 := by
    rw [← toSpanSingleton_smul, smul_eq_mul, mul_one]
  rw [toSpanSingleton_add, baseChange_add, he, LinearMap.baseChange_smul]
  apply LinearMap.ext
  intro x
  rw [LinearMap.add_apply, LinearMap.smul_apply, ← IsScalarTower.algebraMap_smul A, h,
    zero_smul, add_zero]

/-- For every specialization to a division ring the two lines have
one-dimensional intersection, whereas the old intersection has zero image. -/
theorem reduction_inf_line_add_eps (t : R[ε]) (K : Type*) [DivisionRing K] [Algebra R[ε] K] :
    (R[ε] ∙ ((1 : R[ε]), t + ε) ⊓ R[ε] ∙ ((1 : R[ε]), t)).baseChange K = ⊥ ∧
    Module.finrank K ((R[ε] ∙ ((1 : R[ε]), t + ε)).baseChange K ⊓
      (R[ε] ∙ ((1 : R[ε]), t)).baseChange K : Submodule K _) = 1 := by
  have h : algebraMap R[ε] K ε = 0 :=
    isNilpotent_iff_eq_zero.mp ⟨2, by rw [← map_pow, eps_pow_two, map_zero]⟩
  refine ⟨baseChange_inf_line_add_eps t h, ?_⟩
  rw [baseChange_line_add_eps t h, inf_idem]
  rw [span_pair, finrank_baseChange_graph,
    (TensorProduct.AlgebraTensorModule.rid R[ε] K K).finrank_eq, Module.finrank_self]

end DualNumber

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Graph
public import QPainleve.LinearAlgebra.TensorProduct.Submodule
public import TauCeti.Algebra.DualNumber.Basic
public import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.DualNumber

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

/-- The two lines of slopes t and t+ε meet in ε times the first line. -/
theorem inf_line_add_eps (t : R[ε]) :
    R[ε] ∙ ((1 : R[ε]), t + ε) ⊓ R[ε] ∙ ((1 : R[ε]), t) =
      R[ε] ∙ ((ε : R[ε]), ε * t) := by
  have hk := (TauCeti.dualNumber_mul_eps_exact (R := R)).linearMap_ker_eq.trans
    (LinearMap.range_toSpanSingleton _)
  rw [← graph_toSpanSingleton, ← graph_toSpanSingleton, graph_inf_graph, eqLocus_eq_ker_sub,
    toSpanSingleton_add, add_sub_cancel_left, hk,
    Submodule.map_span, Set.image_singleton]
  simp

variable {A : Type*} [Semiring A] [Algebra R[ε] A]

/-- If ε vanishes in the target, the old intersection maps to zero. -/
theorem baseChange_inf_line_add_eps (t : R[ε]) (h : algebraMap R[ε] A ε = 0) :
    (R[ε] ∙ ((1 : R[ε]), t + ε) ⊓ R[ε] ∙ ((1 : R[ε]), t)).baseChange A = ⊥ := by
  rw [inf_line_add_eps]
  simpa using baseChange_span_smul_eq_bot A h ((1 : R[ε]), t)

section

variable {R : Type*} [CommSemiring R] {A : Type*} [Semiring A] [Algebra R[ε] A]

/-- The two extended lines coincide after killing ε. -/
theorem baseChange_line_add_eps (t : R[ε]) (h : algebraMap R[ε] A ε = 0) :
    (R[ε] ∙ ((1 : R[ε]), t + ε)).baseChange A = (R[ε] ∙ ((1 : R[ε]), t)).baseChange A := by
  exact baseChange_line_eq A (by rw [map_add, h, add_zero])

/-- After any specialization killing ε into a semiring satisfying the
strong rank condition, the intersection of the images has rank one. -/
theorem finrank_inf_baseChange_line_add_eps [StrongRankCondition A]
    (t : R[ε]) (h : algebraMap R[ε] A ε = 0) :
    Module.finrank A ((R[ε] ∙ ((1 : R[ε]), t + ε)).baseChange A ⊓
      (R[ε] ∙ ((1 : R[ε]), t)).baseChange A : Submodule A _) = 1 := by
  rw [baseChange_line_add_eps t h, inf_idem]
  rw [← graph_toSpanSingleton, finrank_baseChange_graph,
    (TensorProduct.AlgebraTensorModule.rid R[ε] A A).finrank_eq, Module.finrank_self]

end

/-- After specialization to a reduced semiring with the strong rank condition,
the extended lines intersect in rank one but the old intersection has zero image. -/
theorem reduction_inf_line_add_eps (t : R[ε]) (K : Type*) [Semiring K] [IsReduced K]
    [StrongRankCondition K] [Algebra R[ε] K] :
    (R[ε] ∙ ((1 : R[ε]), t + ε) ⊓ R[ε] ∙ ((1 : R[ε]), t)).baseChange K = ⊥ ∧
    Module.finrank K ((R[ε] ∙ ((1 : R[ε]), t + ε)).baseChange K ⊓
      (R[ε] ∙ ((1 : R[ε]), t)).baseChange K : Submodule K _) = 1 := by
  have h := (isNilpotent_eps.map (algebraMap R[ε] K)).eq_zero
  exact ⟨baseChange_inf_line_add_eps t h, finrank_inf_baseChange_line_add_eps t h⟩

end DualNumber

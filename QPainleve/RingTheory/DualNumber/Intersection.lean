/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Graph
public import QPainleve.LinearAlgebra.TensorProduct.Submodule
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.RingTheory.DualNumber

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Reduction of two intersecting lines over the dual numbers

Over an additively cancellative commutative semiring, the lines of slopes
t and t + ε meet in ε times the first line. Reduction kills that intersection,
while the two reduced lines coincide and still have rank one.
-/

public section

open scoped DualNumber
open LinearMap Submodule

namespace DualNumber

variable {R : Type*} [CommSemiring R] [IsCancelAdd R]

/-- The two lines of slopes t and t+ε meet in ε times the first line. -/
theorem inf_line_add_eps (t : R[ε]) :
    R[ε] ∙ ((1 : R[ε]), t + ε) ⊓ R[ε] ∙ ((1 : R[ε]), t) =
      R[ε] ∙ ((ε : R[ε]), ε * t) := by
  have he : (toSpanSingleton R[ε] R[ε] (t + ε)).eqLocus
      (toSpanSingleton R[ε] R[ε] t) = R[ε] ∙ ε := by
    ext x
    rw [mem_eqLocus, Ideal.mem_span_singleton, ← fst_eq_zero_iff_eps_dvd]
    simp [TrivSqZeroExt.ext_iff, mul_add]
  rw [← graph_toSpanSingleton, ← graph_toSpanSingleton, graph_inf_graph, he, Submodule.map_span,
    Set.image_singleton]
  simp [mul_add, eps_mul_eps]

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

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Graph
public import Mathlib.RingTheory.DualNumber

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

/-- Exactly the multiples of ε are killed by multiplication by ε. -/
theorem ker_mul_eps :
    ker (LinearMap.mul R[ε] R[ε] ε) = R[ε] ∙ (ε : R[ε]) := by
  ext x
  rw [mem_ker, LinearMap.mul_apply', mem_span_singleton]
  constructor
  · intro h
    have hx : x.fst = 0 := by
      simpa [DualNumber.snd_mul] using congrArg TrivSqZeroExt.snd h
    obtain ⟨a, ha⟩ := fst_eq_zero_iff_eps_dvd.mp hx
    exact ⟨a, (mul_comm a _).trans ha.symm⟩
  · rintro ⟨a, rfl⟩
    rw [smul_eq_mul, mul_left_comm, eps_mul_eps, mul_zero]

/-- The two lines of slopes t and t+ε meet in ε times the first line. -/
theorem inf_line_add_eps (t : R[ε]) :
    R[ε] ∙ ((1 : R[ε]), t + ε) ⊓ R[ε] ∙ ((1 : R[ε]), t) =
      R[ε] ∙ ((ε : R[ε]), ε * t) := by
  have he (a : R[ε]) : (LinearMap.mul R[ε] R[ε] a).graph = R[ε] ∙ ((1 : R[ε]), a) := by
    rw [graph_eq_span_one, LinearMap.mul_apply', mul_one]
  rw [← he, ← he, graph_inf_graph, ← map_sub, add_sub_cancel_left, ker_mul_eps,
    Submodule.map_span, Set.image_singleton]
  simp [mul_comm t]

variable {A : Type*} [Semiring A] [Algebra R[ε] A]

/-- If ε vanishes in the target, the old intersection maps to zero. -/
theorem baseChange_inf_line_add_eps (t : R[ε]) (h : algebraMap R[ε] A ε = 0) :
    (R[ε] ∙ ((1 : R[ε]), t + ε) ⊓ R[ε] ∙ ((1 : R[ε]), t)).baseChange A = ⊥ := by
  rw [inf_line_add_eps, baseChange_span, Set.image_singleton, span_singleton_eq_bot]
  have he : ((ε : R[ε]), ε * t) = (ε : R[ε]) • ((1 : R[ε]), t) := by simp
  erw [he, TensorProduct.mk_apply,
    ← TensorProduct.smul_tmul (R := R[ε]) (ε : R[ε]) (1 : A) (N := R[ε] × R[ε]),
    Algebra.smul_def, h,
    zero_mul, TensorProduct.zero_tmul]

/-- The two extended lines coincide after killing ε. -/
theorem baseChange_line_add_eps (t : R[ε]) (h : algebraMap R[ε] A ε = 0) :
    (R[ε] ∙ ((1 : R[ε]), t + ε)).baseChange A = (R[ε] ∙ ((1 : R[ε]), t)).baseChange A := by
  rw [baseChange_span, baseChange_span, Set.image_singleton, Set.image_singleton]
  have he : ((1 : R[ε]), t + ε) =
      ((1 : R[ε]), t) + (ε : R[ε]) • ((0 : R[ε]), (1 : R[ε])) := by simp
  erw [he, map_add, TensorProduct.mk_apply, TensorProduct.mk_apply,
    ← TensorProduct.smul_tmul (R := R[ε]) (ε : R[ε]) (1 : A) (N := R[ε] × R[ε]),
    Algebra.smul_def, h, zero_mul, TensorProduct.zero_tmul,
    add_zero]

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
  have he := finrank_baseChange_graph_one K (LinearMap.mul R[ε] R[ε] t)
  erw [graph_eq_span_one, LinearMap.mul_apply', mul_one] at he
  exact he

end DualNumber

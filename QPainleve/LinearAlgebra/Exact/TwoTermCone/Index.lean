/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Exact.TwoTermCone.Basic
public import Mathlib.Algebra.Module.LinearMap.Index
import TauCeti.LinearAlgebra.Exact

/-!
# Index of the total complex of two two-term rows

The ambient modules may have infinite rank. Only the four row cohomology modules
need to be finite. This is the situation for Čech maps before truncating
the affine chart and the two Laurent fibres.
-/

public section

open Function LinearMap Module Submodule

namespace LinearMap.TwoTermCone

universe a b u e

variable {R : Type*} [Ring R] {A : Type a} {B : Type b} {U : Type u} {E : Type e}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup U] [Module R U] [AddCommGroup E] [Module R E]
    (f : A →ₗ[R] B) (r : A →ₗ[R] U) (s : B →ₗ[R] E) (g : U →ₗ[R] E)
    (h : s.comp f = g.comp r)

/-- The top cohomology is a quotient of the second row cokernel. -/
theorem finite_top [Module.Finite R (E ⧸ range s)] :
    Module.Finite R (E ⧸ range (s.coprod (-g))) :=
  Module.Finite.of_surjective _ (surjective_toTop s g)

/-- The bottom cohomology is a submodule of the first row kernel. -/
theorem finite_bottom [IsNoetherian R (ker r)] :
    Module.Finite R (ker (f.prod r)) :=
  Module.Finite.of_injective
    (Submodule.inclusion (show ker (f.prod r) ≤ ker r by rw [ker_prod]; exact inf_le_right))
    (Submodule.inclusion_injective _)

include h in
/-- The middle group is finite when the second kernel is finite and the first
cokernel is Noetherian. -/
theorem finite_middle [Module.Finite R (ker s)] [IsNoetherian R (U ⧸ range r)] :
    Module.Finite R (Middle f r s g) := by
  have : Module.Finite R (range (toCokernel f r s g)) := by
    rw [← (exact_toCokernel_onCokernels f r s g h).linearMap_ker_eq]
    infer_instance
  exact (exact_fromKernel_toCokernel f r s g h).moduleFinite

variable [StrongRankCondition R] [hA : HasRankNullity.{a} R] [hB : HasRankNullity.{b} R]
    [hU : HasRankNullity.{u} R] [hE : HasRankNullity.{e} R]
    [HasRankNullity.{max b u} R]

include h in
/-- Euler characteristic of the square. For vertical operators acting on rows
of Laurent expansions this reduces the three cohomology dimensions to the two
row indices, independently of the vertical maps. The coefficient ring only
needs rank-nullity. -/
theorem euler_eq_index_sub_index [Module.Finite R (ker r)] [Module.Finite R (ker s)]
    [Module.Finite R (U ⧸ range r)] [Module.Finite R (E ⧸ range s)] :
    (finrank R (ker (f.prod r)) : ℤ) - finrank R (Middle f r s g) +
      finrank R (E ⧸ range (s.coprod (-g))) =
        r.index - s.index := by
  rw [index_eq_finrank_sub, index_eq_finrank_sub]
  have h₀ := by
    letI : HasRankNullity.{a} R := hA
    exact (onKernels f r s g h).finrank_range_add_finrank_ker
  rw [← (kerProdEquiv f r s g h).finrank_eq] at h₀
  have h₁ := by
    letI : HasRankNullity.{b} R := hB
    exact finrank_eq_finrank_range_add_finrank_range_of_exact _ _
      (exact_onKernels_fromKernel f r s g h)
  have h₂ := (exact_fromKernel_toCokernel f r s g h).finrank_eq_finrank_range_add_finrank_range
  have h₃ := by
    letI : HasRankNullity.{u} R := hU
    exact finrank_eq_finrank_range_add_finrank_range_of_exact _ _
      (exact_toCokernel_onCokernels f r s g h)
  have h₄ := by
    letI : HasRankNullity.{e} R := hE
    let := finite_top s g
    exact (exact_onCokernels_toTop f r s g h).finrank_eq_finrank_range_add_finrank_range
  rw [range_eq_top.mpr (surjective_toTop s g), finrank_top] at h₄
  omega

end LinearMap.TwoTermCone

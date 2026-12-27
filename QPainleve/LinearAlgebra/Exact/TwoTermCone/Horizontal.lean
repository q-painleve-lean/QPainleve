/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Exact.TwoTermCone.Index
import QPainleve.Algebra.Module.LinearMap.Index

/-!
# A finite-dimensional correction to a two-term index

Adding a new finite family of variables in degree zero raises the index by
their dimension, even if they map into the image of the original equations.
For a commuting square these variables may be horizontal sections on the discs.
-/

public section

open Function LinearMap Module Submodule

namespace LinearMap

variable {K A H U : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup H] [Module K H] [AddCommGroup U] [Module K U]
    (r : A →ₗ[K] U) (t : H →ₗ[K] U)

namespace TwoTermCone

variable {B E : Type*} [AddCommGroup B] [Module K B] [AddCommGroup E] [Module K E]
    (f : A →ₗ[K] B) (s : B →ₗ[K] E) (g : U →ₗ[K] E)
    (h : s.comp f = g.comp r) (ht : g.comp t = 0)

/-- Extend a square by variables supported in the upper row and annihilated
by the vertical operator. -/
theorem comp_fst_eq_comp_coprod (h : s.comp f = g.comp r) (ht : g.comp t = 0) :
    s.comp (f.comp (fst K A H)) = g.comp (r.coprod t) := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  have ht' := LinearMap.congr_fun ht y
  have h' := LinearMap.congr_fun h x
  simpa only [comp_apply, fst_apply, coprod_apply, map_add, show g (t y) = 0 from ht',
    add_zero] using h'

include h ht in
/-- In a two-row calculation the extra horizontal sections enter in degree zero.
They add their dimension to the Euler characteristic, regardless of intersection
with the image of the sections on the affine chart. -/
theorem euler_eq_index_sub_index_add_finrank
    [FiniteDimensional K (ker r)] [FiniteDimensional K (U ⧸ range r)]
    [FiniteDimensional K (ker s)] [FiniteDimensional K (E ⧸ range s)] [FiniteDimensional K H] :
    let b := (f.comp (fst K A H)).prod (r.coprod t)
    (finrank K (ker b) : ℤ) - finrank K ((ker (s.coprod (-g))).Subquotient (range b)) +
        finrank K (E ⧸ range (s.coprod (-g))) =
      r.index - s.index + finrank K H := by
  let := finite_ker_coprod r t
  let := finite_quotient_range_coprod r t
  simpa only [index_coprod, add_sub_right_comm] using
    euler_eq_index_sub_index _ _ _ _ (comp_fst_eq_comp_coprod r t f s g h ht)

end TwoTermCone

end LinearMap

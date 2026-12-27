/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Restricting a matrix to embedded row and column types
-/

public section

namespace Matrix

/-- Every matrix on injectively indexed rows and columns lifts to a
matrix on the original indices, with no finiteness assumption. -/
theorem submatrix_surjective {m n p q α : Type*} [Nonempty α]
    {i : p → m} {j : q → n} (hi : Function.Injective i) (hj : Function.Injective j) :
    Function.Surjective (fun M : Matrix m n α ↦ M.submatrix i j) :=
  hi.surjective_comp_right.comp (Function.Surjective.piMap fun _ ↦ hj.surjective_comp_right)

end Matrix

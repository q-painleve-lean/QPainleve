/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Subquotient

/-! # Module structures on subquotients after scalar extension -/

public noncomputable section

namespace Submodule.Subquotient

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (S : Type*) [Ring S] [Algebra R S]

/-- Specify the canonical quotient module structure when the recomputed grades
occur in a dependent product. -/
scoped instance recomputedGradeModule (P Q : Submodule R M) :
    Module S ((P.baseChange S).Subquotient (Q.baseChange S)) :=
  Submodule.Quotient.module _

end Submodule.Subquotient

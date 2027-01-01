/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Algebra.Module.Projective.Quotient
import TauCeti.RingTheory.Ideal.Operations

/-! # Projectivity of a submodule modulo an ideal multiple -/

public section

open scoped Pointwise
open Module

namespace Submodule

variable {R B M : Type*} [Semiring R] [Ring B] [Module R B]
    [IsScalarTower R B B]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]

/-- Reduction of a projective submodule modulo a coefficient-projective
quotient of the base is projective over the coefficients. -/
theorem projective_subquotient_smul (P : Submodule B M) (I : Ideal B) [I.IsTwoSided]
    [Projective B P] [Projective R (B ⧸ I)] :
    Projective R (P.Subquotient (I • P)) := by
  unfold Subquotient
  rw [comap_subtype_smul]
  have : Projective (B ⧸ I) (P ⧸ I • (⊤ : Submodule B P)) :=
    (Ideal.Quotient.mk I).projective_quotient_smul_top Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]) (fun _ _ ↦ rfl)
  exact Projective.trans R (B ⧸ I) _

end Submodule

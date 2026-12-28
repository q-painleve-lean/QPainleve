/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.TensorProduct.Finite

/-! # Finite reduction without freeness -/

public section

open scoped TensorProduct Pointwise

namespace Submodule

variable {K O V : Type*} [CommRing K] [CommRing O] [Algebra K O]
    [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower K O V]

/-- Reducing a finite submodule modulo an ideal of finite colength
gives a finite subquotient over the coefficient ring. -/
theorem finite_restrictScalars_subquotient_smul (L : Submodule O V)
    [Module.Finite O L] (I : Ideal O) [Module.Finite K (O ⧸ I)] :
    Module.Finite K ((L.restrictScalars K).Subquotient ((I • L).restrictScalars K)) := by
  change Module.Finite K (L ⧸ (I • L).comap L.subtype)
  rw [comap_smul'' (injective_subtype L) (by simp), comap_subtype_self]
  let e := (TensorProduct.quotTensorEquivQuotSMul L I).restrictScalars K
  have : Module.Finite K ((O ⧸ I) ⊗[O] L) := Module.Finite.trans (O ⧸ I) _
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

end Submodule

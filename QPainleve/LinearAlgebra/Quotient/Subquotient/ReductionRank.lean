/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-! # Reduction of a free lattice over a coefficient algebra -/

public section

open scoped TensorProduct Pointwise
open Module

namespace Submodule

variable {K O V : Type*} [CommRing K] [CommRing O] [Algebra K O]
    [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower K O V]

/-- Reducing a free lattice modulo an ideal multiplies its rank by the
dimension of the residue algebra. The ambient module need not be finite. -/
theorem finrank_restrictScalars_subquotient_smul (L : Submodule O V)
    [Module.Free O L] (I : Ideal O) [Nontrivial K]
    [Module.Free K (O ⧸ I)] :
    finrank K ((L.restrictScalars K).Subquotient ((I • L).restrictScalars K)) =
      finrank K (O ⧸ I) * finrank O L := by
  by_cases hI : I = ⊤
  · subst I
    have : Subsingleton (O ⧸ (⊤ : Ideal O)) :=
      not_nontrivial_iff_subsingleton.mp (fun h ↦ Ideal.Quotient.nontrivial_iff.mp h rfl)
    rw [finrank_zero_of_subsingleton (R := K) (M := O ⧸ (⊤ : Ideal O)),
      zero_mul, top_smul]
    have := Subquotient.subsingleton_iff.mpr (le_refl (L.restrictScalars K))
    exact finrank_zero_of_subsingleton
  have : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : Nontrivial O := (Ideal.Quotient.mk I).domain_nontrivial
  change finrank K (L ⧸ (I • L).comap L.subtype) = _
  rw [comap_smul'' (injective_subtype L) (by simp), comap_subtype_self,
    ← ((TensorProduct.quotTensorEquivQuotSMul L I).restrictScalars K).finrank_eq,
    ← finrank_mul_finrank K (O ⧸ I), finrank_baseChange]

end Submodule

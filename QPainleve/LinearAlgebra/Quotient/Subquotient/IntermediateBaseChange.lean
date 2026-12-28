/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Intermediate
public import TauCeti.LinearAlgebra.TensorProduct.Subquotient
import QPainleve.LinearAlgebra.TensorProduct.Preimage
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Scalar extension of intermediate submodules

The submodule in the subquotient is extended by taking its image.
No flatness of the extension or purity of the flag is required.
-/

public section

open TensorProduct LinearMap

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {S : Type*} [Ring S] [Algebra R S]

namespace Subquotient

variable {P Q : Submodule R M}

/-- Extending an intermediate stage is the same as taking the intermediate
stage of the extended flag in the recomputed subquotient. Only the numerator
needs to remain embedded. -/
theorem baseChange_intermediate (hi : Function.Injective (P.subtype.lTensor S))
    (h : Q ≤ P ∨ P ≤ Q) (A : Submodule R (P.Subquotient Q)) :
    (intermediate P Q A).baseChange S =
      intermediate (P.baseChange S) (Q.baseChange S)
        ((A.baseChange S).map (baseChangeSubquotientEquiv hi h).toLinearMap) := by
  have he : P.subtype.baseChange S =
      (P.baseChange S).subtype ∘ₗ (P.baseChangeEquivOfInjective hi).toLinearMap := by
    ext x
    simp [baseChangeEquivOfInjective_apply]
  rw [intermediate, baseChange_map, baseChange_comap_of_surjective_mkQ_comp _ _ _
    (A.mkQ_surjective.comp (Q.comap P.subtype).mkQ_surjective), he, Submodule.map_comp,
    intermediate, map_equiv_eq_comap_symm, map_equiv_eq_comap_symm,
    ← comap_comp, ← comap_comp]
  congr 2
  ext x
  rw [comp_apply, comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    mkQ_apply, baseChangeSubquotientEquiv_symm_mk]
  exact ((congrArg (baseChangeSubquotientMap hi Q)
    ((P.baseChangeEquivOfInjective hi).apply_symm_apply x).symm).trans
      (baseChangeSubquotientMap_baseChangeEquivOfInjective hi Q _)).symm

end Subquotient

end Submodule

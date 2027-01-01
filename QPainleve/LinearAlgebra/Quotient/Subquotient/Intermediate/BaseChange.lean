/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Intermediate.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Subquotient
import QPainleve.LinearAlgebra.TensorProduct.Preimage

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

/-- Extend an intermediate stage by pulling back along the extended quotient
map and taking the image under the extended inclusion. -/
theorem baseChange_intermediate_eq_map (A : Submodule R (P.Subquotient Q)) :
    (intermediate P Q A).baseChange S =
      ((A.baseChange S).comap ((Q.comap P.subtype).mkQ.baseChange S)).map
        (P.subtype.baseChange S) := by
  rw [intermediate_def, baseChange_map, baseChange_comap_of_surjective_mkQ_comp S A _
    (A.mkQ_surjective.comp (Q.comap P.subtype).mkQ_surjective)]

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
  rw [baseChange_intermediate_eq_map A, he, Submodule.map_comp,
    intermediate_def, map_equiv_eq_comap_symm, map_equiv_eq_comap_symm,
    ← comap_comp, ← comap_comp]
  congr 2
  ext x
  rw [comp_apply, comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    mkQ_apply, baseChangeSubquotientEquiv_symm_mk]
  have heq := baseChangeSubquotientMap_baseChangeEquivOfInjective hi Q
    ((P.baseChangeEquivOfInjective hi).symm x)
  rw [LinearEquiv.apply_symm_apply] at heq
  exact heq.symm

/-- Test a pure tensor in the extended intermediate submodule by the
class of its representative in the original subquotient. -/
theorem tmul_mem_baseChange_intermediate_iff (hi : Function.Injective (P.subtype.lTensor S))
    (A : Submodule R (P.Subquotient Q)) (s : S) (x : P) :
    s ⊗ₜ[R] x.val ∈ (intermediate P Q A).baseChange S ↔
      s ⊗ₜ[R] (Quotient.mk x : P.Subquotient Q) ∈ A.baseChange S := by
  rw [baseChange_intermediate_eq_map A]
  change Function.Injective (P.subtype.baseChange S) at hi
  change P.subtype.baseChange S (s ⊗ₜ[R] x) ∈ _ ↔ _
  rw [← mem_comap, comap_map_eq_of_injective hi, mem_comap, LinearMap.baseChange_tmul]
  rfl

end Subquotient

end Submodule

namespace LinearMap

open Submodule
open Submodule.Subquotient (intermediate intermediate_def tmul_mem_baseChange_intermediate_iff)

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P Q : Submodule R M} {P' Q' : Submodule R N}
    {S : Type*} [Ring S] [Algebra R S]
    (f : M →ₗ[R] N) (hp : P ≤ P'.comap f) (hq : Q ≤ Q'.comap f)
    (A : Submodule R (P.Subquotient Q)) (B : Submodule R (P'.Subquotient Q'))

/-- The subquotient test for an inclusion remains exact over a test
algebra whenever the target numerator stays embedded. -/
theorem baseChange_intermediate_le_comap_iff (hi : Function.Injective (P'.subtype.lTensor S)) :
    (intermediate P Q A).baseChange S ≤
        ((intermediate P' Q' B).baseChange S).comap (f.baseChange S) ↔
      A.baseChange S ≤ (B.baseChange S).comap ((Subquotient.map f hp hq).baseChange S) := by
  rw [baseChange_le_iff_le_comap, baseChange_le_iff_le_comap, intermediate_def A,
    Submodule.map_le_iff_le_comap,
    ← comap_le_comap_iff_of_surjective (Q.comap P.subtype).mkQ_surjective (p := A)]
  refine forall_congr' fun x ↦ forall_congr' fun _ ↦ ?_
  simp only [mem_comap, restrictScalars_mem, TensorProduct.mk_apply, baseChange_tmul,
    mkQ_apply, Subquotient.map_mk]
  exact tmul_mem_baseChange_intermediate_iff hi B 1 ⟨_, hp x.property⟩

end LinearMap

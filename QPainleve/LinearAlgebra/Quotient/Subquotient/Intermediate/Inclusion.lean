/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Intermediate.Basic
public import QPainleve.RingTheory.FittingIdeal.Inclusion
import QPainleve.LinearAlgebra.TensorProduct.Preimage

/-!
# Equations for images of intermediate submodules

Test preservation of a pair of intermediate stages on the original
subquotients. After scalar extension only the target numerator has to
stay embedded. The source stage can acquire a kernel.
-/

public section

open scoped TensorProduct

namespace Submodule.Subquotient

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P Q : Submodule R M} {P' Q' : Submodule R N}
    {S : Type*} [Ring S] [Algebra R S]

/-- Test a pure tensor in the extended intermediate submodule by the
class of its representative in the original subquotient. -/
theorem tmul_mem_baseChange_intermediate_iff (hi : Function.Injective (P.subtype.lTensor S))
    (A : Submodule R (P.Subquotient Q)) (s : S) (x : P) :
    s ⊗ₜ[R] x.val ∈ (intermediate P Q A).baseChange S ↔
      s ⊗ₜ[R] (Quotient.mk x : P.Subquotient Q) ∈ A.baseChange S := by
  rw [intermediate_def, baseChange_map, baseChange_comap_of_surjective_mkQ_comp S A _
    (A.mkQ_surjective.comp (Q.comap P.subtype).mkQ_surjective)]
  change Function.Injective (P.subtype.baseChange S) at hi
  change P.subtype.baseChange S (s ⊗ₜ[R] x) ∈ _ ↔ _
  rw [← mem_comap, comap_map_eq_of_injective hi, mem_comap, LinearMap.baseChange_tmul]
  rfl

variable (f : M →ₗ[R] N) (hp : P ≤ P'.comap f) (hq : Q ≤ Q'.comap f)
    (A : Submodule R (P.Subquotient Q)) (B : Submodule R (P'.Subquotient Q'))

/-- The subquotient test for an inclusion remains exact over a test
algebra whenever the target numerator stays embedded. -/
theorem baseChange_intermediate_le_comap_iff (hi : Function.Injective (P'.subtype.lTensor S)) :
    (intermediate P Q A).baseChange S ≤
        ((intermediate P' Q' B).baseChange S).comap (f.baseChange S) ↔
      A.baseChange S ≤ (B.baseChange S).comap ((map f hp hq).baseChange S) := by
  rw [baseChange_le_iff_le_comap, baseChange_le_iff_le_comap]
  have he (x : P) := tmul_mem_baseChange_intermediate_iff hi B 1 ⟨_, hp x.property⟩
  constructor
  · intro ha y hy
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ y
    rw [mem_comap, restrictScalars_mem, mem_comap, TensorProduct.mk_apply,
      LinearMap.baseChange_tmul, map_mk]
    exact (he x).mp (ha ((coe_mem_intermediate A x).mpr hy))
  · intro ha x hx
    obtain ⟨hx, hx'⟩ := mem_intermediate_iff.mp hx
    have H := ha hx'
    rw [mem_comap, restrictScalars_mem, mem_comap, TensorProduct.mk_apply,
      LinearMap.baseChange_tmul, map_mk] at H
    exact (he ⟨x, hx⟩).mpr H

/-- The entries on the quotient cut out precisely those base changes
on which the map carries the first intermediate submodule into the second. -/
theorem inclusionIdeal_le_ker_iff_baseChange_intermediate
    [Module.Projective R ((P'.Subquotient Q') ⧸ B)]
    (hi : Function.Injective (P'.subtype.lTensor S)) :
    (A.map (map f hp hq)).inclusionIdeal B ≤ RingHom.ker (algebraMap R S) ↔
      (intermediate P Q A).baseChange S ≤
        ((intermediate P' Q' B).baseChange S).comap (f.baseChange S) := by
  rw [inclusionIdeal_le_ker_iff, baseChange_map, map_le_iff_le_comap,
    baseChange_intermediate_le_comap_iff f hp hq A B hi]

end Submodule.Subquotient

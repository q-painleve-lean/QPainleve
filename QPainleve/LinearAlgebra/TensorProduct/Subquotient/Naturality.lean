/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Subquotient.Basic
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Map
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule
import QPainleve.LinearAlgebra.Quotient.Subquotient.Intermediate.Image
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-! # Naturality of the comparison of recomputed interval quotients -/

public section

namespace Submodule

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {U V : Submodule R M} {U' V' : Submodule R N} (S : Type*) [Ring S] [Algebra R S]

/-- The comparison to recomputed intervals commutes with induced maps,
without any injectivity or flatness assumption. -/
theorem Subquotient.baseChangeMap_comp_map (f : M →ₗ[R] N)
    (hv : V ≤ V'.comap f) (hu : U ≤ U'.comap f) :
    baseChangeMap S V' U' ∘ₗ (Subquotient.map f hv hu).baseChange S =
      Subquotient.map (p := V.baseChange S) (q := U.baseChange S)
        (p' := V'.baseChange S) (q' := U'.baseChange S) (f.baseChange S)
        (fun _ hx ↦ baseChange_apply_mem_baseChange (f := f) (Q := V') (fun _ hz ↦ hv hz) hx)
        (fun _ hx ↦ baseChange_apply_mem_baseChange (f := f) (Q := U') (fun _ hz ↦ hu hz) hx) ∘ₗ
        baseChangeMap S V U := by
  apply LinearMap.ext_one_tmul
  intro x
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ x
  simp

/-- Scalar extension of an induced map is the map on recomputed
subquotients if both numerators stay embedded. -/
theorem baseChangeSubquotientEquiv_comp_map (f : M →ₗ[R] N)
    (hv : V ≤ V'.comap f) (hu : U ≤ U'.comap f)
    (hi : Function.Injective (V.subtype.lTensor S)) (h : U ≤ V ∨ V ≤ U)
    (hi' : Function.Injective (V'.subtype.lTensor S)) (h' : U' ≤ V' ∨ V' ≤ U') :
    (baseChangeSubquotientEquiv hi' h').toLinearMap ∘ₗ (Subquotient.map f hv hu).baseChange S =
      Subquotient.map (p := V.baseChange S) (q := U.baseChange S)
        (p' := V'.baseChange S) (q' := U'.baseChange S) (f.baseChange S)
        (fun _ hx ↦ baseChange_apply_mem_baseChange (f := f) (Q := V') (fun _ hz ↦ hv hz) hx)
        (fun _ hx ↦ baseChange_apply_mem_baseChange (f := f) (Q := U') (fun _ hz ↦ hu hz) hx) ∘ₗ
        (baseChangeSubquotientEquiv hi h).toLinearMap := by
  rw [← Subquotient.baseChangeMap_eq_baseChangeSubquotientEquiv S hi h,
    ← Subquotient.baseChangeMap_eq_baseChangeSubquotientEquiv S hi' h',
    Subquotient.baseChangeMap_comp_map]

/-- Vanishing after extension of scalars can be read on the images of
the original submodules when the target numerator stays embedded and
its intersection with the denominator is preserved. -/
theorem Subquotient.baseChange_map_eq_zero_iff {S : Type*} [Ring S] [Algebra R S]
    (f : M →ₗ[R] N) (hv : V ≤ V'.comap f) (hu : U ≤ U'.comap f)
    (hi : Function.Injective (V'.subtype.lTensor S))
    (h : (V' ⊓ U').baseChange S = V'.baseChange S ⊓ U'.baseChange S) :
    (map f hv hu).baseChange S = 0 ↔ (V.baseChange S).map (f.baseChange S) ≤ U'.baseChange S := by
  rw [← LinearMap.cancel_left (baseChangeMap_injective S hi h), LinearMap.comp_zero,
    baseChangeMap_comp_map, ← LinearMap.zero_comp (baseChangeMap S V U),
    LinearMap.cancel_right (baseChangeMap_surjective S V U), map_eq_zero_iff]

end Submodule

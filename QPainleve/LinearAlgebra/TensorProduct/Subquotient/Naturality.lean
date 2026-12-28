/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Subquotient
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-! # Naturality of the comparison of recomputed interval quotients -/

public section

namespace Submodule

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {U V : Submodule R M} {U' V' : Submodule R N} (S : Type*) [CommRing S] [Algebra R S]

theorem baseChange_le_comap_baseChange {f : M →ₗ[R] N} (h : V ≤ V'.comap f) :
    V.baseChange S ≤ (V'.baseChange S).comap (f.baseChange S) :=
  fun _ hx ↦ baseChange_apply_mem_baseChange (f := f) (Q := V') (fun _ hx ↦ h hx) hx

/-- Scalar extension of an induced map is the map on recomputed
subquotients if both numerators stay embedded. -/
theorem baseChangeSubquotientEquiv_comp_map (f : M →ₗ[R] N)
    (hv : V ≤ V'.comap f) (hu : U ≤ U'.comap f)
    (hi : Function.Injective (V.subtype.lTensor S)) (h : U ≤ V ∨ V ≤ U)
    (hi' : Function.Injective (V'.subtype.lTensor S)) (h' : U' ≤ V' ∨ V' ≤ U') :
    (baseChangeSubquotientEquiv hi' h').toLinearMap ∘ₗ (Subquotient.map f hv hu).baseChange S =
      Subquotient.map (f.baseChange S) (baseChange_le_comap_baseChange S hv)
        (baseChange_le_comap_baseChange S hu) ∘ₗ (baseChangeSubquotientEquiv hi h).toLinearMap := by
  apply LinearMap.ext_one_tmul
  intro x
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ x
  simp [Subquotient.map_mk, baseChangeSubquotientEquiv_tmul_mk]

end Submodule

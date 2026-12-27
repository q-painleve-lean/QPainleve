/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension

import QPainleve.LinearAlgebra.Quotient.Subquotient
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Base change of a kernel with relatively flat quotient

For a short exact sequence of `A`-modules ending in an `R`-flat module, the first
term pulls back to the kernel of the pulled-back projection along any `R → S`. We use
the coefficient algebra `A ⊗[R] S` without any flatness condition on `S`.
-/

public noncomputable section

open scoped TensorProduct

namespace Function.Exact

variable {R A K M Q : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup K] [Module A K] [AddCommGroup M] [Module A M]
    [AddCommGroup Q] [Module A Q] [Module R Q] [IsScalarTower R A Q] [Module.Flat R Q]
    {i : K →ₗ[A] M} {f : M →ₗ[A] Q} (h : Function.Exact i f)
    (hi : Function.Injective i) (hf : Function.Surjective f) (S : Type*) [Ring S] [Algebra R S]

include h hf hi in
/-- In a short exact sequence with relatively flat last term, the first map
stays injective after an arbitrary change of ground ring. -/
theorem baseChange_injective_of_surjective_of_flat :
    Function.Injective (i.baseChange (A ⊗[R] S)) := by
  let : Module R K := Module.compHom K (algebraMap R A)
  let : Module R M := Module.compHom M (algebraMap R A)
  have : IsScalarTower R A K := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  rw [LinearMap.baseChange_eq_lTensor]
  exact (LinearMap.injective_lTensor_iff_injective_lTensor_restrictScalars S _).mpr
    (LinearMap.lTensor_injective_of_exact_of_flat (f.restrictScalars R) hf _ hi h S)

/-- Pulling back a short exact sequence ending in a relatively flat module
identifies its first term with the kernel of the pulled-back surjection.
Use `LinearMap.exact_subtype_ker_map` for kernels and
`LinearMap.exact_subtype_mkQ` for submodule quotients. -/
def kerBaseChangeEquivOfRestrictFlat :
    (A ⊗[R] S) ⊗[A] K ≃ₗ[A ⊗[R] S] (f.baseChange (A ⊗[R] S)).ker := by
  refine Function.Exact.linearEquivOfInjective ?_
    (h.baseChange_injective_of_surjective_of_flat (R := R) hi hf S)
  rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
  exact lTensor_exact _ h hf

/-- The comparison induces the original base-changed map on every tensor. -/
@[simp]
theorem kerBaseChangeEquivOfRestrictFlat_apply (z : (A ⊗[R] S) ⊗[A] K) :
    ↑(h.kerBaseChangeEquivOfRestrictFlat hi hf S z) = i.baseChange (A ⊗[R] S) z :=
  Function.Exact.coe_linearEquivOfInjective_apply _ _ z

/-- The inverse comparison is computed by testing equality in the ambient module. -/
@[simp]
theorem kerBaseChangeEquivOfRestrictFlat_symm_apply_eq
    (z : (f.baseChange (A ⊗[R] S)).ker) (x : (A ⊗[R] S) ⊗[A] K) :
    (h.kerBaseChangeEquivOfRestrictFlat hi hf S).symm z = x ↔
      z.val = i.baseChange (A ⊗[R] S) x := by
  rw [LinearEquiv.symm_apply_eq, Subtype.ext_iff, kerBaseChangeEquivOfRestrictFlat_apply]

end Function.Exact

namespace Submodule

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    (S : Type*) [Ring S] [Algebra R S]

/-- An inclusion with relatively flat quotient stays injective after an arbitrary
change of ground ring, even if the new algebra is nonflat. -/
theorem baseChange_inclusion_injective_of_flat {N L : Submodule A M} (h : N ≤ L)
    [Module.Flat R (L ⧸ N.comap L.subtype)] :
    Function.Injective ((inclusion h).baseChange (A ⊗[R] S)) := by
  have he : Function.Exact (inclusion h) (N.comap L.subtype).mkQ := by
    rw [LinearMap.exact_iff, ker_mkQ, range_inclusion]
  exact he.baseChange_injective_of_surjective_of_flat (inclusion_injective h) (mkQ_surjective _) S

/-- The composite inclusion along a descending flag remains injective after base
change when all successive quotients are flat over the ground ring. -/
theorem baseChange_inclusion_injective_of_flag (L : ℕ → Submodule A M) (d : ℕ)
    (hle : ∀ i < d, L (i + 1) ≤ L i)
    (hf : ∀ i < d, Module.Flat R (L i ⧸ (L (i + 1)).comap (L i).subtype))
    : ∃ h : L d ≤ L 0, Function.Injective ((inclusion h).baseChange (A ⊗[R] S)) := by
  obtain ⟨hl, hflat⟩ := flat_subquotient_flag L d hle hf
  exact ⟨hl, baseChange_inclusion_injective_of_flat S hl⟩

end Submodule

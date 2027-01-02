/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-! # The tautological projective lattice in a base-changed module -/

public noncomputable section

open scoped TensorProduct
open Submodule

namespace TauCeti.ProjectiveLattice

variable (B K C : Type*) [CommRing B] [CommRing K] [Algebra B K] [FaithfulSMul B K]
    [AddCommGroup C] [Module B C]

private theorem injective_mk_one [Module.Flat B C] :
    Function.Injective (TensorProduct.mk B K C 1) := by
  have he : ⇑(TensorProduct.mk B K C 1) =
      LinearMap.rTensor C (Algebra.linearMap B K) ∘ (TensorProduct.lid B C).symm := by
    ext x
    simp
  rw [he]
  exact (Module.Flat.rTensor_preserves_injective_linearMap (M := C)
    (Algebra.linearMap B K) (FaithfulSMul.algebraMap_injective B K)).comp
    (TensorProduct.lid B C).symm.injective

variable [Module.Finite B C] [Module.Projective B C]

/-- A finite projective `B`-module embeds as a projective lattice in its
base change `K ⊗[B] C` whenever `B → K` is injective. -/
def tensorProduct : ProjectiveLattice B K (K ⊗[B] C) where
  toSubmodule := LinearMap.range (TensorProduct.mk B K C 1)
  fg := Submodule.fg_range _
  projective := Module.Projective.of_equiv
    (LinearEquiv.ofInjective (TensorProduct.mk B K C 1) (injective_mk_one B K C))
  span_eq_top := by
    rw [LinearMap.coe_range]
    exact (TensorProduct.isBaseChange B C K).span_range_eq_top

@[simp] theorem toSubmodule_tensorProduct :
    (tensorProduct B K C).toSubmodule = LinearMap.range (TensorProduct.mk B K C 1) := by rfl

@[simp] theorem mem_tensorProduct (x : K ⊗[B] C) :
    x ∈ tensorProduct B K C ↔ x ∈ LinearMap.range (TensorProduct.mk B K C 1) := by
  rw [← mem_toSubmodule, toSubmodule_tensorProduct]

/-- The canonical `B`-linear equivalence from a finite projective module
onto its tautological lattice in `K ⊗[B] C`. -/
def tensorProductEquiv : C ≃ₗ[B] (tensorProduct B K C).toSubmodule :=
  LinearEquiv.ofInjective (TensorProduct.mk B K C 1) (injective_mk_one B K C)

@[simp] theorem tensorProductEquiv_apply (x : C) :
    (tensorProductEquiv B K C x : K ⊗[B] C) = 1 ⊗ₜ[B] x := (rfl)

end TauCeti.ProjectiveLattice

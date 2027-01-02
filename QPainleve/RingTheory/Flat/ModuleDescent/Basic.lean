/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import Mathlib.RingTheory.Flat.Equalizer
public import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Effective descent of modules over a flat algebra

The coaction records the gluing map in one direction. The descended module consists
of the vectors fixed by the coaction. Flatness suffices to recover the given module
by extension of scalars, without finiteness hypotheses.
-/

public section

open TensorProduct

namespace QPainleve

section Semiring

variable (R S M : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- Descent data for an `S`-module along `R → S`, expressed by a coaction.
The action of `S` on the tensor product is on the left factor. -/
@[ext]
structure ModuleDescent where
  /-- The coaction in the scalar extension of the underlying `R`-module. -/
  coaction : M →ₗ[S] S ⊗[R] M
  /-- Multiplying the two factors after coaction recovers the original vector. -/
  counit_coaction (x : M) : (LinearMap.id : M →ₗ[R] M).liftBaseChange S (coaction x) = x
  /-- The cocycle condition after adjoining a second copy of `S`. -/
  coassoc (x : M) :
    (coaction.restrictScalars R).lTensor S (coaction x) =
      (TensorProduct.mk R S M 1).lTensor S (coaction x)

namespace ModuleDescent

attribute [simp] counit_coaction

variable {R S M} (D : ModuleDescent R S M)

/-- The counit is a left inverse of the coaction. -/
theorem coaction_injective : Function.Injective D.coaction :=
  Function.LeftInverse.injective D.counit_coaction

/-- The descended submodule is the equalizer of the coaction and `x ↦ 1 ⊗ x`. -/
def descended : Submodule R M :=
  (D.coaction.restrictScalars R).eqLocus (TensorProduct.mk R S M 1)

@[simp] theorem mem_descended_iff {x : M} : x ∈ D.descended ↔ D.coaction x = 1 ⊗ₜ[R] x :=
  Iff.rfl

@[simp] theorem coaction_coe_descended (x : D.descended) :
    D.coaction (x : M) = 1 ⊗ₜ[R] (x : M) := D.mem_descended_iff.mp x.property

/-- The extension of the inclusion sends scalar multiples of fixed elements to pure
tensors under the coaction. -/
private theorem coaction_liftBaseChange (x : S ⊗[R] D.descended) :
    D.coaction (D.descended.subtype.liftBaseChange S x) = D.descended.subtype.lTensor S x := by
  have h : D.coaction ∘ₗ D.descended.subtype.liftBaseChange S =
      D.descended.subtype.baseChange S := by
    ext y
    simp
  exact LinearMap.congr_fun h x

end ModuleDescent

end Semiring

namespace ModuleDescent

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
  (D : ModuleDescent R S M)

/-- Over a flat algebra, extending the descended module recovers the original module. -/
theorem isBaseChange [Module.Flat R S] : IsBaseChange S D.descended.subtype := by
  apply IsBaseChange.iff_liftBaseChange_bijective.mpr
  constructor
  · intro x y he
    apply Module.Flat.lTensor_preserves_injective_linearMap D.descended.subtype
      D.descended.injective_subtype
    rw [← D.coaction_liftBaseChange, ← D.coaction_liftBaseChange, he]
  · intro x
    have h : D.coaction x ∈ LinearMap.range
        (AlgebraTensorModule.lTensor S S D.descended.subtype) := by
      unfold descended
      rw [← Module.Flat.eqLocus_lTensor_eq]
      exact D.coassoc x
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp h
    exact ⟨y, D.coaction_injective ((D.coaction_liftBaseChange y).trans hy)⟩

/-- The comparison isomorphism furnished by effective descent. -/
noncomputable def baseChangeEquiv [Module.Flat R S] : S ⊗[R] D.descended ≃ₗ[S] M :=
  D.isBaseChange.equiv

/-- The comparison is the equivalence induced by inclusion of fixed elements. -/
theorem baseChangeEquiv_def [Module.Flat R S] : D.baseChangeEquiv = D.isBaseChange.equiv := by rfl

@[simp] theorem baseChangeEquiv_tmul [Module.Flat R S] (s : S) (x : D.descended) :
    D.baseChangeEquiv (s ⊗ₜ[R] x) = s • (x : M) :=
  D.isBaseChange.equiv_tmul s x

/-- The comparison isomorphism intertwines the canonical and given coactions. -/
theorem coaction_baseChangeEquiv [Module.Flat R S] (x : S ⊗[R] D.descended) :
    D.coaction (D.baseChangeEquiv x) = D.descended.subtype.lTensor S x :=
  D.coaction_liftBaseChange x

@[simp] theorem baseChangeEquiv_symm_coe [Module.Flat R S] (x : D.descended) :
    D.baseChangeEquiv.symm (x : M) = 1 ⊗ₜ[R] x := by
  apply D.baseChangeEquiv.injective
  simp

end ModuleDescent

end QPainleve

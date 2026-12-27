/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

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

variable (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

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

/-- The extension of the inclusion sends scalar multiples of fixed elements to pure
tensors under the coaction. -/
private theorem coaction_liftBaseChange (x : S ⊗[R] D.descended) :
    D.coaction (D.descended.subtype.liftBaseChange S x) = D.descended.subtype.lTensor S x := by
  have h : D.coaction ∘ₗ D.descended.subtype.liftBaseChange S =
      D.descended.subtype.baseChange S := by
    ext y
    simp [D.mem_descended_iff.mp y.property]
  exact LinearMap.congr_fun h x

/-- Over a flat algebra, extending the descended module recovers the original module. -/
theorem isBaseChange [Module.Flat R S] : IsBaseChange S D.descended.subtype := by
  apply IsBaseChange.iff_liftBaseChange_bijective.mpr
  constructor
  · intro x y he
    apply Module.Flat.lTensor_preserves_injective_linearMap D.descended.subtype
      D.descended.injective_subtype
    rw [← D.coaction_liftBaseChange, ← D.coaction_liftBaseChange, he]
  · intro x
    have hex := (D.coaction.restrictScalars R - TensorProduct.mk R S M 1).exact_subtype_ker_map
    rw [← LinearMap.eqLocus_eq_ker_sub] at hex
    change Function.Exact D.descended.subtype _ at hex
    obtain ⟨y, hy⟩ := (Module.Flat.lTensor_exact S hex (D.coaction x)).mp (by
      rw [LinearMap.lTensor_sub, LinearMap.sub_apply, D.coassoc, sub_self])
    exact ⟨y, D.coaction_injective ((D.coaction_liftBaseChange y).trans hy)⟩

/-- The comparison isomorphism furnished by effective descent. -/
noncomputable def baseChangeEquiv [Module.Flat R S] : S ⊗[R] D.descended ≃ₗ[S] M :=
  D.isBaseChange.equiv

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

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Flat.ModuleDescent.Basic
public import TauCeti.RingTheory.Flat.Amitsur.Basic

/-!
# Canonical descent of a scalar extension

For a faithfully flat algebra the degree-zero Amitsur differential identifies the
descended submodule of a scalar extension with the original module.
-/

public section

open TensorProduct

namespace QPainleve.ModuleDescent

section Semiring

variable (R S M : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

/-- The canonical descent datum on the extension of scalars of an `R`-module. -/
noncomputable def baseChange : ModuleDescent R S (S ⊗[R] M) where
  coaction := (TensorProduct.mk R S M 1).baseChange S
  counit_coaction x := by
    induction x using TensorProduct.inductionOn with
    | tmul s m => simp [smul_tmul']
    | add x y hx hy => simp only [map_add, hx, hy]
  coassoc x := by
    induction x using TensorProduct.inductionOn with
    | tmul s m => simp
    | add x y hx hy => simp only [map_add, hx, hy]

theorem baseChange_coaction :
    (baseChange R S M).coaction = (TensorProduct.mk R S M 1).baseChange S := by rfl

@[simp] theorem baseChange_coaction_tmul (s : S) (m : M) :
    (baseChange R S M).coaction (s ⊗ₜ[R] m) = s ⊗ₜ[R] (1 ⊗ₜ[R] m) :=
  (rfl)

end Semiring

variable (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M]

variable [Module.FaithfullyFlat R S]

/-- The fixed elements of the canonical coaction are exactly the tensors `1 ⊗ m`. -/
theorem descended_baseChange :
    (baseChange R S M).descended = LinearMap.range (TensorProduct.mk R S M 1) := by
  ext x
  rw [mem_descended_iff, ← sub_eq_zero, LinearMap.mem_range]
  simpa [TauCeti.Amitsur.d₀_def, baseChange, LinearMap.baseChange_eq_lTensor] using
    Module.FaithfullyFlat.exact_mk_one_lTensor_sub_mk_one S M x

/-- Faithfully flat descent of the canonical datum recovers the original module. -/
noncomputable def equivDescendedBaseChange : M ≃ₗ[R] (baseChange R S M).descended :=
  (LinearEquiv.ofInjective (TensorProduct.mk R S M 1)
    (Module.FaithfullyFlat.tensorProduct_mk_injective M)).trans
      (LinearEquiv.ofEq _ _ (descended_baseChange R S M).symm)

@[simp] theorem coe_equivDescendedBaseChange_apply (m : M) :
    (equivDescendedBaseChange R S M m : S ⊗[R] M) = 1 ⊗ₜ[R] m :=
  (rfl)

end QPainleve.ModuleDescent

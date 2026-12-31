/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Prod.Basic
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-! # Cokernel of a pair of surjections -/

public noncomputable section

open Submodule Function

namespace LinearMap

variable {R M P Q : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    {f : M →ₗ[R] P} {g : M →ₗ[R] Q} (hf : Surjective f) (hg : Surjective g)

/-- For two surjections the common obstruction is the difference
of any two lifts, taken modulo the sum of the kernels. -/
def cokernelProdEquivOfSurjective (f : M →ₗ[R] P) (g : M →ₗ[R] Q)
    (hf : Surjective f) (hg : Surjective g) :
    ((P × Q) ⧸ range (f.prod g)) ≃ₗ[R] M ⧸ (ker f ⊔ ker g) :=
  (cokerEquivOfComp (f := (ker f).mkQ.prod (ker g).mkQ) (g := f.prod g)
    (LinearEquiv.refl R M)
    ((f.quotKerEquivOfSurjective hf).prodCongr (g.quotKerEquivOfSurjective hg))
    rfl).symm ≪≫ₗ cokernelProdMkQEquiv (ker f) (ker g)

@[simp] theorem cokernelProdEquivOfSurjective_mk (x y : M) :
    f.cokernelProdEquivOfSurjective g hf hg (Submodule.Quotient.mk (f x, g y)) =
      Submodule.Quotient.mk (y - x) := by
  rw [cokernelProdEquivOfSurjective, LinearEquiv.trans_apply,
    cokerEquivOfComp_symm_mk (f := (ker f).mkQ.prod (ker g).mkQ) (g := f.prod g)
      (LinearEquiv.refl R M)
      ((f.quotKerEquivOfSurjective hf).prodCongr (g.quotKerEquivOfSurjective hg)) rfl (f x, g y)]
  simp only [LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
    quotKerEquivOfSurjective_symm_apply, cokernelProdMkQEquiv_mk]

@[simp] theorem cokernelProdEquivOfSurjective_symm_mk (x : M) :
    (f.cokernelProdEquivOfSurjective g hf hg).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (0, g x) := by
  apply (f.cokernelProdEquivOfSurjective g hf hg).symm_apply_eq.mpr
  simpa only [map_zero, sub_zero] using (cokernelProdEquivOfSurjective_mk hf hg 0 x).symm

end LinearMap

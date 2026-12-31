/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Dual.Kernel.BaseChange

/-! # Transport of solutions by an equivalence of dual cokernels -/

public noncomputable section

open scoped TensorProduct
open Module TauCeti

namespace LinearMap

variable {R M N M' N' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Projective R M] [Projective R N]
    [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    [Module.Finite R M'] [Projective R M'] [Projective R N']
    (d : M →ₗ[R] N) (d' : M' →ₗ[R] N')

local notation "C" => (Dual R M ⧸ range d.dualMap)
local notation "C'" => (Dual R M' ⧸ range d'.dualMap)

/-- Pull solutions back along an identification of their coordinate modules.
The test algebra can be non-flat. -/
def kerBaseChangeCongr (e : C' ≃ₗ[R] C) (S : Type*) [CommRing S] [Algebra R S] :
    ker (d.baseChange S) ≃ₗ[S] ker (d'.baseChange S) :=
  (d.kerBaseChangeEquivDualCokerDualMap S).trans
    ((LinearEquiv.baseChange R S C' C e).dualMap.trans
      (d'.kerBaseChangeEquivDualCokerDualMap S).symm)

variable (e : (Dual R M' ⧸ range d'.dualMap) ≃ₗ[R] (Dual R M ⧸ range d.dualMap))
    (S : Type*) [CommRing S] [Algebra R S]

@[simp] theorem kerBaseChangeCongr_symm :
    (d.kerBaseChangeCongr d' e S).symm = d'.kerBaseChangeCongr d e.symm S := by
  rfl

/-- Each coordinate of a transported solution is the corresponding
coordinate of the original solution. -/
@[simp] theorem kerBaseChangeEquivDualCokerDualMap_kerBaseChangeCongr
    (x : ker (d.baseChange S)) (s : S) (c : C') :
    d'.kerBaseChangeEquivDualCokerDualMap S (d.kerBaseChangeCongr d' e S x) (s ⊗ₜ[R] c) =
      d.kerBaseChangeEquivDualCokerDualMap S x (s ⊗ₜ[R] e c) := by
  simp [kerBaseChangeCongr]

@[simp] theorem kerBaseChangeCongr_refl :
    d.kerBaseChangeCongr d (LinearEquiv.refl R C) S = LinearEquiv.refl _ _ := by
  apply LinearEquiv.ext
  intro x
  apply (d.kerBaseChangeEquivDualCokerDualMap S).injective
  refine LinearMap.ext_one_tmul fun c ↦ ?_
  simp

/-- Transport through two changes of presentation agrees with transport
through their composite. -/
theorem kerBaseChangeCongr_trans
    {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Module.Finite R P] [Projective R P] [Projective R Q]
    (p : P →ₗ[R] Q) (g : (Dual R P ⧸ range p.dualMap) ≃ₗ[R] C') :
    (d.kerBaseChangeCongr d' e S).trans (d'.kerBaseChangeCongr p g S) =
      d.kerBaseChangeCongr p (g.trans e) S := by
  apply LinearEquiv.ext
  intro x
  apply (p.kerBaseChangeEquivDualCokerDualMap S).injective
  refine LinearMap.ext_one_tmul fun c ↦ ?_
  simp

variable {S} {T : Type*} [CommRing T] [Algebra R T]

/-- Coordinates commute with every change of the test algebra. -/
theorem kerBaseChangeEquivDualCokerDualMap_rTensor (f : S →ₐ[R] T)
    {x : ker (d.baseChange S)} {y : ker (d.baseChange T)}
    (h : y.val = f.toLinearMap.rTensor M x.val) (c : C) :
    d.kerBaseChangeEquivDualCokerDualMap T y (1 ⊗ₜ[R] c) =
      f (d.kerBaseChangeEquivDualCokerDualMap S x (1 ⊗ₜ[R] c)) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  simpa [h] using f.baseChangeEvaluation_rTensor ((1 : S) ⊗ₜ[R] φ) x.val

/-- The linear identifications of solution spaces commute with every change
of the test algebra, even at points where the kernel jumps in rank. -/
theorem kerBaseChangeCongr_naturality (f : S →ₐ[R] T)
    {x : ker (d.baseChange S)} {y : ker (d.baseChange T)}
    (h : y.val = f.toLinearMap.rTensor M x.val) :
    (d.kerBaseChangeCongr d' e T y).val =
      f.toLinearMap.rTensor M' (d.kerBaseChangeCongr d' e S x).val := by
  let z : ker (d'.baseChange T) :=
    ⟨f.toLinearMap.rTensor M' (d.kerBaseChangeCongr d' e S x).val, by
      rw [mem_ker, ← rTensor_baseChange,
        mem_ker.mp (d.kerBaseChangeCongr d' e S x).property, map_zero]⟩
  suffices d.kerBaseChangeCongr d' e T y = z from congrArg Subtype.val this
  apply (d'.kerBaseChangeEquivDualCokerDualMap T).injective
  refine LinearMap.ext_one_tmul fun c ↦ ?_
  rw [d'.kerBaseChangeEquivDualCokerDualMap_rTensor f
      (x := d.kerBaseChangeCongr d' e S x) (y := z) rfl,
    kerBaseChangeEquivDualCokerDualMap_kerBaseChangeCongr,
    kerBaseChangeEquivDualCokerDualMap_kerBaseChangeCongr,
    d.kerBaseChangeEquivDualCokerDualMap_rTensor f h]

end LinearMap

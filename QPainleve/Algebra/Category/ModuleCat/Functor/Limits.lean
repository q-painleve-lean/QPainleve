/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.Algebra.Category.ModuleCat.Kernels
import TauCeti.CategoryTheory.Limits.ConcreteCategory.Basic

/-! # Evaluating simultaneous quotients in modules -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] {R : Type*} [Ring R]
    (G : C ⥤ ModuleCat.{v} R)
    {I : Type*} (P : I → C) [HasProduct P]
    [PreservesLimit (Discrete.functor P) G]
    [PreservesLimit (Discrete.functor (fun i ↦ G.obj (P i))) (forget (ModuleCat.{v} R))]

/-- A product preserved by G, expressed as a module of families. -/
def productLinearEquiv :
    G.obj (∏ᶜ P) ≃ₗ[R] ∀ i, G.obj (P i) :=
  LinearEquiv.ofBijective (LinearMap.pi fun i ↦ (G.map (Pi.π P i)).hom)
    (Concrete.bijective_fan_projections
      ((Fan.isLimitMapConeEquiv G P _) (isLimitOfPreserves G (limit.isLimit (Discrete.functor P)))))

@[simp] theorem productLinearEquiv_apply (x : G.obj (∏ᶜ P)) (i : I) :
    G.productLinearEquiv P x i = G.map (Pi.π P i) x := by rfl

variable [HasZeroMorphisms C] [G.PreservesZeroMorphisms] {M N : C}

/-- Evaluate a preserved cokernel as the quotient by the linear range. -/
def cokernelLinearEquiv (f : N ⟶ M) [HasCokernel f] [PreservesColimit (parallelPair f 0) G] :
    G.obj (cokernel f) ≃ₗ[R] (G.obj M ⧸ LinearMap.range (G.map f).hom) :=
  (PreservesCokernel.iso G f ≪≫ ModuleCat.cokernelIsoRangeQuotient (G.map f)).toLinearEquiv

@[simp] theorem cokernelLinearEquiv_π (f : N ⟶ M) [HasCokernel f]
    [PreservesColimit (parallelPair f 0) G] (x : G.obj M) :
    G.cokernelLinearEquiv f (G.map (cokernel.π f) x) =
      (LinearMap.range (G.map f).hom).mkQ x := by
  change (G.map (cokernel.π f) ≫ (PreservesCokernel.iso G f).hom ≫
    (ModuleCat.cokernelIsoRangeQuotient (G.map f)).hom) x = _
  rw [PreservesCokernel.π_iso_hom_assoc, ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom]
  rfl

@[simp] theorem cokernelLinearEquiv_symm_mk (f : N ⟶ M) [HasCokernel f]
    [PreservesColimit (parallelPair f 0) G] (x : G.obj M) :
    (G.cokernelLinearEquiv f).symm (Submodule.Quotient.mk x) = G.map (cokernel.π f) x :=
  (G.cokernelLinearEquiv f).symm_apply_eq.mpr (G.cokernelLinearEquiv_π f x).symm

end CategoryTheory.Functor

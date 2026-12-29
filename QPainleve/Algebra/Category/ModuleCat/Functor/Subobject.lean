/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Functor.Limits
public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import Mathlib.CategoryTheory.Subobject.Basic
import TauCeti.Algebra.Category.ModuleCat.Range

/-! # Subobjects and intervals evaluated in modules -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Subobject

universe v

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] {R : Type*} [Ring R]
    (G : C ⥤ ModuleCat.{v} R) {M : C} {U V : Subobject M} (h : U ≤ V)
    [Mono (G.map V.arrow)] [HasZeroMorphisms C] [G.PreservesZeroMorphisms]
    [HasCokernel (ofLE _ _ h)] [PreservesColimit (parallelPair (ofLE _ _ h) 0) G]

/-- An interval of subobjects evaluates to a linear subquotient.
Only the upper inclusion must remain monic. -/
def intervalLinearEquiv :
    G.obj (cokernel (ofLE _ _ h)) ≃ₗ[R]
      (LinearMap.range (G.map V.arrow).hom).Subquotient (LinearMap.range (G.map U.arrow).hom) :=
  (PreservesCokernel.iso G _ ≪≫ ModuleCat.cokernelIsoQuotientOfInjective
    (G.map (ofLE _ _ h)) (G.map V.arrow) ((ModuleCat.mono_iff_injective _).mp inferInstance)
    rfl (by rw [← map_comp, ofLE_arrow])).toLinearEquiv

@[simp] theorem intervalLinearEquiv_π (x : G.obj (V : C)) :
    G.intervalLinearEquiv h (G.map (cokernel.π (ofLE _ _ h)) x) =
      Submodule.Quotient.mk ((G.map V.arrow).hom.rangeRestrict x) := by
  rw [intervalLinearEquiv, Iso.toLinearEquiv_apply, Iso.trans_hom, ← ModuleCat.comp_apply,
    PreservesCokernel.π_iso_hom_assoc, ModuleCat.cokernel_π_cokernelIsoQuotientOfInjective_hom]
  rfl

@[simp] theorem intervalLinearEquiv_symm_mk (x : G.obj (V : C)) :
    (G.intervalLinearEquiv h).symm (Submodule.Quotient.mk ((G.map V.arrow).hom.rangeRestrict x)) =
      G.map (cokernel.π (ofLE _ _ h)) x :=
  (G.intervalLinearEquiv h).symm_apply_eq.mpr (G.intervalLinearEquiv_π h x).symm

end CategoryTheory.Functor

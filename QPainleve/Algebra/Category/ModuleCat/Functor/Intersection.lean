/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Functor.Subobject
public import Mathlib.CategoryTheory.Subobject.Lattice

/-! # Intersections evaluated by an equivalence with modules -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Subobject

universe v w

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] {R : Type*} [Ring R]
    (G : C ⥤ ModuleCat.{v} R) [G.IsEquivalence] {M : C}
    [LocallySmall.{w} C] [WellPowered.{w} C] [HasWidePullbacks.{w} C]
    [HasCoproducts.{w} C] [HasImages C] [InitialMonoClass C]
    {I : Type*} (P : I → Subobject M)

/-- Linear coordinates for an arbitrary intersection, with the original
inclusion into the evaluated ambient object. -/
def iInfLinearEquiv :
    G.obj (⨅ i, P i : Subobject M) ≃ₗ[R] ↥(⨅ i, LinearMap.range (G.map (P i).arrow).hom) :=
  (LinearEquiv.ofInjective (G.map (⨅ i, P i : Subobject M).arrow).hom
    ((ModuleCat.mono_iff_injective (G.map (⨅ i, P i : Subobject M).arrow)).mp
      inferInstance)).trans (LinearEquiv.ofEq _ _ (by
        simpa only [subobjectRangeOrderIso_apply] using (G.subobjectRangeOrderIso M).map_iInf P))

@[simp] theorem iInfLinearEquiv_apply (x : G.obj (⨅ i, P i : Subobject M)) :
    (G.iInfLinearEquiv P x : G.obj M) = G.map (⨅ i, P i : Subobject M).arrow x := by
  rfl

end CategoryTheory.Functor

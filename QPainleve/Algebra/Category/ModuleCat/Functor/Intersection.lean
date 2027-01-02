/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Subobject
import QPainleve.CategoryTheory.Subobject.Inf.Equivalence
import TauCeti.Algebra.Category.ModuleCat.Subobject

/-! # Intersections evaluated by a module-valued functor -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Subobject

universe v w

namespace CategoryTheory.Functor

attribute [local instance high] CompleteSemilatticeInf.toInfSet
attribute [local instance 150] CategoryTheory.locallySmall_self

variable {C : Type*} [Category* C] {R : Type*} [Ring R]
    (G : C ⥤ ModuleCat.{v} R) {M : C}
    [LocallySmall.{w} C] [WellPowered.{w} C] [HasWidePullbacks.{w} C]
    {I : Type*} (P : I → Subobject M)

/-- Linear coordinates for an intersection preserved by the given functor. -/
def iInfLinearEquivOfMkMap [Mono (G.map (⨅ i, P i).arrow)] [∀ i, Mono (G.map (P i).arrow)]
    (h : Subobject.mk (G.map (⨅ i, P i).arrow) = ⨅ i, Subobject.mk (G.map (P i).arrow)) :
    G.obj (⨅ i, P i : Subobject M) ≃ₗ[R] ↥(⨅ i, LinearMap.range (G.map (P i).arrow).hom) :=
  (LinearEquiv.ofInjective (G.map (⨅ i, P i : Subobject M).arrow).hom
    ((ModuleCat.mono_iff_injective (G.map (⨅ i, P i : Subobject M).arrow)).mp
      inferInstance)).trans (LinearEquiv.ofEq _ _ (by
        let e := ModuleCat.subobjectModule (G.obj M)
        let : CompleteSemilatticeInf (Subobject (G.obj M)) :=
          Subobject.completeSemilatticeInf.{v}
        let : CompleteLattice (Subobject (G.obj M)) :=
          completeLatticeOfCompleteSemilatticeInf (Subobject (G.obj M))
        have he := (congrArg e h).trans (e.map_iInf (fun i ↦ Subobject.mk (G.map (P i).arrow)))
        simpa only [e, ModuleCat.subobjectModule_mk] using! he))

@[simp] theorem iInfLinearEquivOfMkMap_apply [Mono (G.map (⨅ i, P i).arrow)]
    [∀ i, Mono (G.map (P i).arrow)]
    (h : Subobject.mk (G.map (⨅ i, P i).arrow) = ⨅ i, Subobject.mk (G.map (P i).arrow))
    (x : G.obj (⨅ i, P i : Subobject M)) :
    (G.iInfLinearEquivOfMkMap P h x : G.obj M) = G.map (⨅ i, P i : Subobject M).arrow x := by
  rfl

variable [G.IsEquivalence]

/-- Linear coordinates for an arbitrary intersection, with the original
inclusion into the evaluated ambient object. -/
def iInfLinearEquiv :
    G.obj (⨅ i, P i : Subobject M) ≃ₗ[R] ↥(⨅ i, LinearMap.range (G.map (P i).arrow).hom) :=
  G.iInfLinearEquivOfMkMap P (Functor.mk_map_iInf_arrow_of_equivalence.{w, v} G P)

@[simp] theorem iInfLinearEquiv_apply (x : G.obj (⨅ i, P i : Subobject M)) :
    (G.iInfLinearEquiv P x : G.obj M) = G.map (⨅ i, P i : Subobject M).arrow x := by
  rfl

end CategoryTheory.Functor

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Functor.Limits
public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import Mathlib.CategoryTheory.Subobject.Basic
import TauCeti.Algebra.Category.ModuleCat.Subobject
import TauCeti.CategoryTheory.Subobject.Equivalence

/-! # Subobjects and intervals evaluated in modules -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Subobject

universe v

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] {R : Type*} [Ring R]
    (G : C ⥤ ModuleCat.{v} R) {M : C}

/-- An equivalence with modules identifies the subobject lattice with
the lattice of ranges of the mapped inclusions. -/
def subobjectRangeOrderIso [G.IsEquivalence] (M : C) :
    Subobject M ≃o Submodule R (G.obj M) :=
  (G.asEquivalence.subobjectOrderIso M).trans (G.obj M).subobjectModule

@[simp] theorem subobjectRangeOrderIso_apply [G.IsEquivalence] (U : Subobject M) :
    G.subobjectRangeOrderIso M U = LinearMap.range (G.map U.arrow).hom := by
  unfold subobjectRangeOrderIso
  conv_lhs => rw [← mk_arrow U]
  rw [OrderIso.trans_apply, Equivalence.subobjectOrderIso_mk, ModuleCat.subobjectModule_mk]
  rfl

variable {U V : Subobject M} (h : U ≤ V)

/-- Evaluating the inclusion into the upper endpoint and then identifying
it with its range gives the usual denominator inside that range. -/
theorem range_map_ofLE :
    (LinearMap.range (G.map (ofLE _ _ h)).hom).map
        (G.map V.arrow).hom.rangeRestrict =
      Submodule.comap (LinearMap.range (G.map V.arrow).hom).subtype
        (LinearMap.range (G.map U.arrow).hom) := by
  apply Submodule.map_injective_of_injective
    (LinearMap.range (G.map V.arrow).hom).injective_subtype
  have he : (G.map V.arrow).hom.comp (G.map (ofLE _ _ h)).hom = (G.map U.arrow).hom := by
    rw [← ModuleCat.hom_comp, ← map_comp, ofLE_arrow]
  rw [← Submodule.map_comp, LinearMap.subtype_comp_rangeRestrict, ← LinearMap.range_comp,
    he, Submodule.map_comap_eq, Submodule.range_subtype, eq_comm, inf_eq_right]
  rw [← he]
  exact LinearMap.range_comp_le_range _ _

variable [Mono (G.map V.arrow)] [HasZeroMorphisms C] [G.PreservesZeroMorphisms]
    [HasCokernel (ofLE _ _ h)] [PreservesColimit (parallelPair (ofLE _ _ h) 0) G]

/-- An interval of subobjects evaluates to a linear subquotient.
Only the upper inclusion must remain monic. -/
def intervalLinearEquiv :
    G.obj (cokernel (ofLE _ _ h)) ≃ₗ[R]
      (LinearMap.range (G.map V.arrow).hom).Subquotient (LinearMap.range (G.map U.arrow).hom) :=
  (G.cokernelLinearEquiv _).trans (Submodule.Quotient.equiv _ _
    (LinearEquiv.ofInjective (G.map V.arrow).hom (ModuleCat.mono_iff_injective _ |>.mp
      inferInstance)) (G.range_map_ofLE h))

@[simp] theorem intervalLinearEquiv_π (x : G.obj (V : C)) :
    G.intervalLinearEquiv h (G.map (cokernel.π (ofLE _ _ h)) x) =
      Submodule.Quotient.mk ((G.map V.arrow).hom.rangeRestrict x) := by
  rw [intervalLinearEquiv, LinearEquiv.trans_apply, cokernelLinearEquiv_π]
  rfl

end CategoryTheory.Functor

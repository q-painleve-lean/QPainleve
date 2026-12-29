/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import QPainleve.AlgebraicGeometry.Scheme.ClosedPoint
import TauCeti.AlgebraicGeometry.IdealSheaf.PushforwardSubscheme
public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Boundary
import QPainleve.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.CategoryTheory.Linear.FullyFaithful
import TauCeti.LinearAlgebra.LinearEquiv.Basic
public import QPainleve.AlgebraicGeometry.Curves.RationalTree.ResidueExt

/-! # Evaluation of a two-extension against a rational tree -/

public section

open CategoryTheory CategoryTheory.Abelian MonoidalCategory DerivedCategory
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.HomShift
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v

namespace AlgebraicGeometry.Scheme.IdealSheafData.HasNonnegativeTreeDegree

variable {X : Scheme.{u}} {k : Type u} [Field k] [X.Over (Spec (.of k))]
  [IsLocallyNoetherian X] [HasDerivedCategory.{v} X.Modules]
  {L : InvertibleSheaf X} {I : X.IdealSheafData} {d : ℕ} {p : X}
  (h : HasNonnegativeTreeDegree k L I d) (D : InvertibleSheaf X)

local notation "R" => (X.presheaf.stalk p)
local notation "M" => (L.obj ⊗ I.pushforwardSubscheme)
local notation "F" => (singleFunctor X.Modules (0 : ℤ))
local notation "P" => (Functor.obj F (skyscraperResidueField p))
local notation "B" => (Functor.obj F D.obj)
local notation "Q" => (Functor.obj F (D.obj ⊗ M))

include h

open scoped Classical in
/-- In a regular surface germ at a rational closed point, every nonzero
boundary evaluates onto all degree-two morphisms, even at a node. Its rank is
one on the tree and zero off it. -/
theorem surjective_evaluation_and_finrank_of_ne_zero
    [IsRegularLocalRing R] (hd : ringKrullDim R = 2)
    (hr : (X ↘ Spec (.of k)).residueDegree p = 1)
    {δ : P ⟶ (B)⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧} (hδ : δ ≠ 0) :
    Function.Surjective (HomShift.evaluation k Q δ) ∧
    Module.finrank k (LinearMap.range (HomShift.evaluation k Q δ)) =
      (if p ∈ I.support then 1 else 0) ∧
    Module.finrank k (LinearMap.ker (HomShift.evaluation k Q δ)) =
      (if p ∈ I.support then d else d + 1) := by
  have hp := (X ↘ Spec (.of k)).isClosed_singleton_of_residueDegree_eq_one hr
  obtain ⟨η, hη, he⟩ := exists_ne_zero_residueExtTensorEvaluation_eq_evaluation k hp hδ
  have hD := (nonempty_linearEquiv_stalk_of_isInvertible D.obj p).map LinearEquiv.symm
  obtain ⟨hs, hrank, hk⟩ := h.surjective_residueExtTensorEvaluation_and_finrank_ker
    (n := 2) hd hr D.obj hD hη
  let e := skyscraperResidueFieldHomShiftLinearEquiv k hp (D.obj ⊗ M) 2
  have hsurj : Function.Surjective (HomShift.evaluation k Q δ) := by
    intro f
    obtain ⟨s, hs⟩ := hs (e f)
    exact ⟨(F).map (tensorWithSection D.obj s), e.injective ((he M s).symm.trans hs)⟩
  let a := (tensorWithSectionEquiv k D.obj M).trans
    ((F).homLinearEquiv k D.obj (D.obj ⊗ M))
  refine ⟨hsurj, ?_, ?_⟩
  · rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hrank
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
    exact e.finrank_eq.trans hrank
  · refine (LinearMap.kerEquivOfComp (f := residueExtTensorEvaluation k p D.obj M η)
      (g := HomShift.evaluation k Q δ) a e.symm ?_).finrank_eq.symm.trans hk
    apply LinearMap.ext
    intro s
    simp only [LinearMap.comp_apply, a, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      tensorWithSectionEquiv_apply, Functor.homLinearEquiv_apply]
    exact e.symm_apply_eq.mpr (he M s)

end AlgebraicGeometry.Scheme.IdealSheafData.HasNonnegativeTreeDegree

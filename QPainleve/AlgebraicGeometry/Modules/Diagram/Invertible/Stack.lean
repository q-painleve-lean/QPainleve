/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import QPainleve.AlgebraicGeometry.Modules.Diagram.Invertible.Comparison
public import TauCeti.CategoryTheory.Bicategory.Functor.Core
import QPainleve.CategoryTheory.Bicategory.Functor.Core.Composition
import QPainleve.CategoryTheory.Sites.Descent.Precomposition
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.CategoryTheory.Sites.Descent.Core

/-!
# Descent of lines on diagrams of schemes

A line on the test scheme need not come with a quasi-coherence witness.
We transfer descent from the pseudofunctor of invertible quasi-coherent modules,
both on the diagram itself and after restriction to a family of tests.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {I K : Type*} [Category* I] [Category* K] (X : I ⥤ Scheme.{u}) (F : K ⥤ I)

/-- Effective descent for lines and arbitrary module maps is equivalent to
descent for the restriction of the stack of invertible modules. -/
theorem linesOn_fullsubcategory_isStack_iff (J : GrothendieckTopology I) :
    (linesOn X).fullsubcategory.IsStack J ↔
      (X.op.toPseudofunctor.comp invertiblePseudofunctor).IsStack J :=
  (Pseudofunctor.isStack_iff_of_isEquivalence (linesOnComparison X)
    (fun U ↦ linesOnComparison_isEquivalence X ⟨op U⟩)).symm

/-- After restriction to a family of tests, only the composite diagram of
underlying schemes matters for effective descent. -/
theorem comp_linesOn_fullsubcategory_isStack_iff (J : GrothendieckTopology K) :
    (F.op.toPseudofunctor.comp (linesOn X).fullsubcategory).IsStack J ↔
      ((F ⋙ X).op.toPseudofunctor.comp invertiblePseudofunctor).IsStack J := by
  let η := F.op.toPseudofunctor.whiskerLeft (linesOnComparison X)
  exact (Pseudofunctor.isStack_iff_of_isEquivalence η
    (fun U ↦ linesOnComparison_isEquivalence X ⟨op (F.obj U)⟩)).symm.trans
      (invertiblePseudofunctor.isStack_comp_comp_iff F X J)

variable {S : Scheme.{u}} {B : Over S} {J : GrothendieckTopology Scheme.{u}}

/-- The line coordinate over a base scheme is itself an fpqc stack. -/
instance linesOn_forget_fullsubcategory_core_isStack (S : Scheme.{u}) :
    (linesOn (Over.forget S)).fullsubcategory.core.IsStack (Scheme.fpqcTopology.over S) := by
  have := (linesOn_fullsubcategory_isStack_iff (Over.forget S) _).mpr
    (invertiblePseudofunctor.isStack_over S Scheme.fpqcTopology)
  infer_instance

/-- On the iterated slice of a relative parameter object the groupoid of
lines on the underlying test scheme is a stack for any topology coarser than fpqc. -/
theorem linesOn_fullsubcategory_core_isStack_of_iteratedSlice
    (Y : Over B ⥤ Scheme.{u}) (hY : Y ≅ Over.forget B ⋙ Over.forget S)
    (hJ : J ≤ Scheme.fpqcTopology) :
    (linesOn Y).fullsubcategory.core.IsStack ((J.over S).over B) := by
  have : invertiblePseudofunctor.{u}.IsStack J := Pseudofunctor.IsStack.of_le hJ
  have := (linesOn_fullsubcategory_isStack_iff Y _).mpr
    (invertiblePseudofunctor.isStack_comp_of_iso_forget_comp_forget hY J)
  infer_instance

/-- The same descent statement holds when the family of test schemes
is specified by a diagram and a choice of objects over those schemes. -/
theorem comp_linesOn_fullsubcategory_core_isStack_of_iteratedSlice
    (Y : Over B ⥤ I) (hY : Y ⋙ X ≅ Over.forget B ⋙ Over.forget S)
    (hJ : J ≤ Scheme.fpqcTopology) :
    (Y.op.toPseudofunctor.comp (linesOn X).fullsubcategory.core).IsStack
      ((J.over S).over B) := by
  rw [← Pseudofunctor.core_comp]
  have : invertiblePseudofunctor.{u}.IsStack J := Pseudofunctor.IsStack.of_le hJ
  have := (comp_linesOn_fullsubcategory_isStack_iff X Y _).mpr
    (invertiblePseudofunctor.isStack_comp_of_iso_forget_comp_forget hY J)
  infer_instance

end AlgebraicGeometry.Scheme.Modules

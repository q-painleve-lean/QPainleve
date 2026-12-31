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
import QPainleve.CategoryTheory.Sites.Descent.Precomposition
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.CategoryTheory.Sites.Descent.Core

/-!
# Descent of lines on diagrams of schemes

A line on the test scheme need not come with a quasi-coherence witness.
We transfer descent from the pseudofunctor of invertible quasi-coherent modules,
first for module maps and then for the fibrewise groupoid of isomorphisms.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {I : Type*} [Category* I] (X : I ⥤ Scheme.{u})

/-- Effective descent for lines and arbitrary module maps is equivalent to
descent for the restriction of the stack of invertible modules. -/
theorem linesOn_fullsubcategory_isStack_iff (J : GrothendieckTopology I) :
    (linesOn X).fullsubcategory.IsStack J ↔
      (X.op.toPseudofunctor.comp invertiblePseudofunctor).IsStack J :=
  (Pseudofunctor.isStack_iff_of_isEquivalence (linesOnComparison X)
    (fun U ↦ linesOnComparison_isEquivalence X ⟨op U⟩)).symm

variable {S : Scheme.{u}}

/-- Lines over a base scheme satisfy fpqc descent for arbitrary module maps. -/
instance linesOn_forget_fullsubcategory_isStack (S : Scheme.{u}) :
    (linesOn (Over.forget S)).fullsubcategory.IsStack (Scheme.fpqcTopology.over S) :=
  (linesOn_fullsubcategory_isStack_iff (Over.forget S) _).mpr
    (invertiblePseudofunctor.isStack_over S Scheme.fpqcTopology)

/-- In particular the groupoid of lines over a base scheme is an fpqc stack. -/
instance linesOn_forget_fullsubcategory_core_isStack (S : Scheme.{u}) :
    (linesOn (Over.forget S)).fullsubcategory.core.IsStack (Scheme.fpqcTopology.over S) :=
  Pseudofunctor.core_isStack _

/-- Lines with arbitrary module maps satisfy fpqc descent on the slice
over a relative test scheme. -/
instance linesOn_fullsubcategory_isStack_of_iteratedSlice (B : Over S) :
    (linesOn (Over.forget B ⋙ Over.forget S)).fullsubcategory.IsStack
      ((Scheme.fpqcTopology.over S).over B) :=
  (linesOn_fullsubcategory_isStack_iff _ _).mpr
    (invertiblePseudofunctor.isStack_comp_of_iso_forget_comp (Iso.refl _)
      (Scheme.fpqcTopology.over S))

/-- The groupoid of lines on the underlying test scheme is an fpqc stack
on the same iterated slice. -/
instance linesOn_fullsubcategory_core_isStack_of_iteratedSlice (B : Over S) :
    (linesOn (Over.forget B ⋙ Over.forget S)).fullsubcategory.core.IsStack
      ((Scheme.fpqcTopology.over S).over B) :=
  Pseudofunctor.core_isStack _

end AlgebraicGeometry.Scheme.Modules

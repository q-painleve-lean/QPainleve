/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-! # Precomposition by an equivalence of a bicategory -/

public section

namespace CategoryTheory.Bicategory.Equivalence

variable {B : Type*} [Bicategory B] {a b : B}

/-- Precomposition by the forward arrow of an equivalence induces an equivalence
on hom categories, with quasi-inverse given by precomposition by the inverse arrow. -/
instance isEquivalence_precomp_hom (e : Bicategory.Equivalence a b) (d : B) :
    (precomp d e.hom).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (precomp d e.hom) (precomp d e.inv)
    ((leftUnitorNatIso b d).symm ≪≫ (precomposing b b d).mapIso e.counit.symm ≪≫
      associatorNatIsoRight e.inv e.hom d)
    ((associatorNatIsoRight e.hom e.inv d).symm ≪≫
      (precomposing a a d).mapIso e.unit.symm ≪≫ leftUnitorNatIso a d)).isEquivalence_functor

end CategoryTheory.Bicategory.Equivalence

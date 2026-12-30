/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.HomFromProjective.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.Linear

/-! # Linear comparison for maps from projective stalks -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Linear form of the comparison between maps from a projective stalk and cohomology. -/
def homFromProjectiveSingleLinearEquiv (k : Type*) [Ring k] [Linear k C]
    (P : C) [Projective P] (K : DerivedCategory C) (n : ℤ) :
    ((singleFunctor C n).obj P ⟶ K) ≃ₗ[k] (P ⟶ (homologyFunctor C n).obj K) where
  __ := TauCeti.homFromProjectiveSingleAddEquiv P K n
  map_smul' a f := by
    change TauCeti.homFromProjectiveSingleAddEquiv P K n (a • f) =
      a • TauCeti.homFromProjectiveSingleAddEquiv P K n f
    simp only [TauCeti.homFromProjectiveSingleAddEquiv_apply, Functor.map_smul,
      Linear.comp_smul]

@[simp] lemma homFromProjectiveSingleLinearEquiv_apply (k : Type*) [Ring k] [Linear k C]
    (P : C) [Projective P] (K : DerivedCategory C) (n : ℤ)
    (f : (singleFunctor C n).obj P ⟶ K) :
    homFromProjectiveSingleLinearEquiv k P K n f =
      (singleFunctorCompHomologyFunctorIso C n).inv.app P ≫ (homologyFunctor C n).map f :=
  TauCeti.homFromProjectiveSingleAddEquiv_apply P K n f

end DerivedCategory

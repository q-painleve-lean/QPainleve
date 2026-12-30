/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! # Graded cohomology on the unbounded derived category -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace DerivedCategory

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The family of all cohomology functors as a single graded object. -/
abbrev gradedHomologyFunctor : DerivedCategory C ⥤ GradedObject ℤ C :=
  Functor.pi' (C := fun _ ↦ C) (homologyFunctor C)

instance : (gradedHomologyFunctor C).ReflectsIsomorphisms where
  reflects f _ := (DerivedCategory.isIso_iff C f).mpr fun i ↦
    GradedObject.isIso_apply_of_isIso ((gradedHomologyFunctor C).map f) i

/-- Computing graded cohomology on complexes agrees with computing it in the localization. -/
def gradedHomologyFunctorFactors :
    Q ⋙ gradedHomologyFunctor C ≅ HomologicalComplex.gradedHomologyFunctor C (.up ℤ) :=
  NatIso.pi' (C := fun _ ↦ C) (fun n ↦ homologyFunctorFactors C n)

@[simp]
lemma gradedHomologyFunctorFactors_hom_app (K : CochainComplex C ℤ) (n : ℤ) :
    (gradedHomologyFunctorFactors C).hom.app K n = (homologyFunctorFactors C n).hom.app K := by rfl

@[simp]
lemma gradedHomologyFunctorFactors_inv_app (K : CochainComplex C ℤ) (n : ℤ) :
    (gradedHomologyFunctorFactors C).inv.app K n = (homologyFunctorFactors C n).inv.app K := by rfl

end DerivedCategory

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Graded.Equivalence
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import TauCeti.Algebra.Homology.DerivedCategory.SingleTriangle.Splitting
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-! # The obstruction to faithfulness of graded cohomology -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace DerivedCategory

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- A connecting morphism of objects of the heart is invisible in all cohomological degrees. -/
theorem gradedHomologyFunctor_map_singleδ {S : ShortComplex C} (hS : S.ShortExact) :
    (gradedHomologyFunctor C).map hS.singleδ = 0 := by
  apply GradedObject.hom_ext
  intro i
  change (homologyFunctor C i).map hS.singleδ = 0
  by_cases hi : i = 0
  · subst i
    have e := ((singleFunctors C).shiftIso 1 (-1) 0 (by decide)).app S.X₁
    exact IsZero.eq_of_tgt
      ((isZero_homologyFunctor_obj_singleFunctor_obj S.X₁ (n := -1) (m := 0) (by decide)).of_iso
        ((homologyFunctor C 0).mapIso e)) _ _
  · exact (isZero_homologyFunctor_obj_singleFunctor_obj S.X₃ hi).eq_of_src _ _

/-- Faithfulness forces all short exact sequences to split. Conversely, when every
object is projective, graded cohomology is even an equivalence. -/
theorem faithful_gradedHomologyFunctor_iff :
    (gradedHomologyFunctor C).Faithful ↔ ∀ X : C, Projective X := by
  constructor
  · intro h X
    refine ⟨fun {Y Z} f g _ ↦ ?_⟩
    have hs := TauCeti.kernelSequence_shortExact g
    have : IsSplitEpi g := by
      apply hs.singleδ_eq_zero_iff.mp
      apply (gradedHomologyFunctor C).map_injective
      rw [gradedHomologyFunctor_map_singleδ]
      exact (GradedObject.hom_ext _ _ fun i ↦ ((homologyFunctor C i).map_zero _ _).symm)
    exact ⟨f ≫ section_ g, by simp⟩
  · intro h
    have := isEquivalence_gradedHomologyFunctor_of_forall_projective C h
    infer_instance

end DerivedCategory

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Ample
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian

/-! # Epimorphisms from sums of negative twists -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory Filter TauCeti.AlgebraicGeometry

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [HasDerivedCategory.{w} X.Modules]
    (P : ObjectProperty (DerivedCategory X.Modules))
    [P.IsClosedUnderFiniteProducts] [P.IsClosedUnderIsomorphisms] {L : InvertibleSheaf X}

/-- If a class closed under isomorphisms and finite products contains arbitrarily
negative powers of an ample line bundle, every coherent sheaf is a quotient of
a coherent sheaf in the class, with coherent kernel. -/
theorem exists_epi_singleFunctor_of_isAmple (hL : (LineBundleClass.mk L).IsAmple)
    (h : ∃ᶠ n in atTop, P ((singleFunctor X.Modules 0).obj (TauCeti.tensorPow L n).dual.obj))
    (M : X.Modules) [M.IsFinitePresentation] :
    ∃ (B : X.Modules) (p : B ⟶ M), B.IsFinitePresentation ∧ (kernel p).IsFinitePresentation ∧
      Epi p ∧ P ((singleFunctor X.Modules 0).obj B) := by
  obtain ⟨n, ⟨k, p, hp⟩, hP⟩ :=
    ((M.eventually_exists_epi_biproduct_tensorPow_dual_of_isAmple L hL).and_frequently h).exists
  let f (_ : Fin k) : X.Modules := (TauCeti.tensorPow L n).dual.obj
  have hB : (⨁ f).IsFinitePresentation := isFinitePresentation_biproduct _
  refine ⟨⨁ f, p, hB, isFinitePresentation_kernel p, hp, ?_⟩
  exact P.prop_of_iso ((singleFunctor X.Modules 0).mapBiproduct f).symm
    (P.prop_of_isLimit_fan (biproduct.isLimit _) fun _ ↦ hP)

end AlgebraicGeometry.Scheme.Modules

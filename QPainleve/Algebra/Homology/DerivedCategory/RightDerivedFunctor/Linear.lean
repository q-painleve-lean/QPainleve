/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Adjunction
public import TauCeti.CategoryTheory.Adjunction.Linear
public import TauCeti.Algebra.Homology.DerivedCategory.Linear

/-! # Linearity of unbounded derived functors -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

open TauCeti DerivedCategory

variable (R : Type*) [Ring R]
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]
    [HasDerivedCategory C] [HasDerivedCategory D]

instance TauCeti.kInjectiveReplacement_linear [HasKInjectiveResolutions C] :
    (kInjectiveReplacement C).Linear R :=
  (kInjectiveReplacementAdjunction C).right_adjoint_linear R

namespace CategoryTheory.Functor

variable (F : C ⥤ D) [F.Additive] [F.Linear R]

instance rightDerivedFunctor_linear [HasKInjectiveResolutions C] :
    F.rightDerivedFunctor.Linear R :=
  linear_of_iso R F.rightDerivedFunctorIsoKInjectiveReplacement.symm

instance mapDerivedCategory_linear [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    F.mapDerivedCategory.Linear R := by
  have : (Q ⋙ F.mapDerivedCategory).Linear R := linear_of_iso R F.mapDerivedCategoryFactors.symm
  exact linear_of_Q_comp R _

end CategoryTheory.Functor

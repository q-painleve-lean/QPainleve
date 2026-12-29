/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic

/-! # Cohomology of right derived functors on K-injective models -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe u v w u' v' w'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C]
    [HasDerivedCategory.{w} C] [TauCeti.HasKInjectiveResolutions C]
    {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
    (F : C ⥤ D) [F.Additive] {K : DerivedCategory C}

/-- Compute the cohomology of a right derived functor on any K-injective model. -/
def homologyRightDerivedFunctorIsoOfIsKInjective
    {I : CochainComplex C ℤ} [I.IsKInjective] (e : Q.obj I ≅ K) (n : ℤ) :
    (homologyFunctor _ n).obj (F.rightDerivedFunctor.obj K) ≅
      ((F.mapHomologicalComplex _).obj I).homology n :=
  (homologyFunctor _ n).mapIso (F.rightDerivedFunctor.mapIso e.symm ≪≫
    F.rightDerivedFunctorObjIso I) ≪≫
    (homologyFunctorFactors _ n).app _

/-- On the chosen model the comparison is induced by the K-injective computation of
the derived functor and the factorization of homology through localization. -/
@[reassoc (attr := simp)]
theorem homologyRightDerivedFunctorIsoOfIsKInjective_hom_comp
    {I : CochainComplex C ℤ} [I.IsKInjective] (e : Q.obj I ≅ K) (n : ℤ) :
    (homologyFunctor D n).map (F.rightDerivedFunctor.map e.hom) ≫
        (F.homologyRightDerivedFunctorIsoOfIsKInjective e n).hom =
      (homologyFunctor D n).map (F.rightDerivedFunctorObjIso I).hom ≫
        (homologyFunctorFactors D n).hom.app ((F.mapHomologicalComplex _).obj I) := by
  simp [homologyRightDerivedFunctorIsoOfIsKInjective]

/-- A chain map representing a morphism on K-injective models computes its
action on the cohomology of a right derived functor. -/
@[reassoc]
theorem homologyRightDerivedFunctorIsoOfIsKInjective_hom_naturality
    {L : DerivedCategory C} {I J : CochainComplex C ℤ}
    [I.IsKInjective] [J.IsKInjective] (e : Q.obj I ≅ K) (e' : Q.obj J ≅ L)
    (n : ℤ) (f : K ⟶ L) (g : I ⟶ J) (hg : f ≫ e'.inv = e.inv ≫ Q.map g) :
    (homologyFunctor _ n).map (F.rightDerivedFunctor.map f) ≫
        (homologyRightDerivedFunctorIsoOfIsKInjective F e' n).hom =
      (homologyRightDerivedFunctorIsoOfIsKInjective F e n).hom ≫
        HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex _).map g) n := by
  have h := (F.rightDerivedFunctor.map_commSq (CommSq.mk hg)).vert_comp
    (CommSq.mk (F.rightDerivedFunctorObjIso_hom_naturality g))
  exact (((homologyFunctor _ n).map_commSq h).vert_comp
    (CommSq.mk ((homologyFunctorFactors _ n).hom.naturality
      ((F.mapHomologicalComplex _).map g)))).w

/-- Simplify the map given explicitly by a chain map between the two models. -/
@[reassoc (attr := simp↓)]
theorem homologyRightDerivedFunctorIsoOfIsKInjective_hom_map
    {L : DerivedCategory C} {I J : CochainComplex C ℤ}
    [I.IsKInjective] [J.IsKInjective] (e : Q.obj I ≅ K) (e' : Q.obj J ≅ L)
    (n : ℤ) (g : I ⟶ J) :
    (homologyFunctor _ n).map (F.rightDerivedFunctor.map (e.inv ≫ Q.map g ≫ e'.hom)) ≫
        (homologyRightDerivedFunctorIsoOfIsKInjective F e' n).hom =
      (homologyRightDerivedFunctorIsoOfIsKInjective F e n).hom ≫
        HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex _).map g) n := by
  exact homologyRightDerivedFunctorIsoOfIsKInjective_hom_naturality F e e' n _ g (by simp)

end CategoryTheory.Functor

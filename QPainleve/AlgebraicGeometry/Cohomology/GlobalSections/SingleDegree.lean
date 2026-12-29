/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.GlobalSections
public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Basic
public import QPainleve.Algebra.Homology.DerivedCategory.RightDerivedFunctor.SingleDegree

/-! # Recovering coefficients from derived global sections in a single degree -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- Recover any coefficient module on a section from the cohomology in its
presentation degree. No acyclicity or quasi-coherence is required. -/
def homologyDerivedGlobalSectionsIsoOfPushforward {K : DerivedCategory X.Modules}
    (s : Spec (.of R) ⟶ X) [s.IsOver (Spec (.of R))]
    (M : (Spec (.of R)).Modules) {n : ℤ}
    (e : K ≅ (singleFunctor X.Modules n).obj ((pushforward s).obj M)) :
    (homologyFunctor (ModuleCat R) n).obj ((derivedGlobalSections R X).obj K) ≅
      (moduleSpecΓFunctor (R := .of R)).obj M :=
  (homologyFunctor (ModuleCat R) n).mapIso ((derivedGlobalSections R X).mapIso e) ≪≫
    ((globalSectionsBaseFunctor R X).rightDerivedFunctorSingleSelfIso n).app _ ≪≫
    (pushforwardCompGlobalSectionsBaseIso (R := R) s).app M ≪≫
    (globalSectionsBaseSpecIso R).app M

/-- On the presented single object, recovery is the usual comparison with ordinary
sections followed by the pushforward and spectrum identifications. -/
@[reassoc (attr := simp)]
theorem homologyDerivedGlobalSectionsIsoOfPushforward_hom_comp
    {K : DerivedCategory X.Modules} (s : Spec (.of R) ⟶ X) [s.IsOver (Spec (.of R))]
    (M : (Spec (.of R)).Modules) {n : ℤ}
    (e : K ≅ (singleFunctor X.Modules n).obj ((pushforward s).obj M)) :
    (homologyFunctor _ n).map ((derivedGlobalSections R X).map e.inv) ≫
        (homologyDerivedGlobalSectionsIsoOfPushforward R s M e).hom =
      ((globalSectionsBaseFunctor R X).rightDerivedFunctorSingleSelfIso n).hom.app
        ((pushforward s).obj M) ≫
        (pushforwardCompGlobalSectionsBaseIso (R := R) s).hom.app M ≫
        (globalSectionsBaseSpecIso R).hom.app M := by
  simp [homologyDerivedGlobalSectionsIsoOfPushforward]

/-- A map respecting the presentations acts on recovered coefficients by global sections. -/
@[reassoc]
theorem homologyDerivedGlobalSectionsIsoOfPushforward_hom_naturality
    {K L : DerivedCategory X.Modules} (s : Spec (.of R) ⟶ X) [s.IsOver (Spec (.of R))]
    {M N : (Spec (.of R)).Modules} {n : ℤ}
    (e : K ≅ (singleFunctor X.Modules n).obj ((pushforward s).obj M))
    (e' : L ≅ (singleFunctor X.Modules n).obj ((pushforward s).obj N))
    (f : K ⟶ L) (g : M ⟶ N)
    (h : f ≫ e'.hom = e.hom ≫ (singleFunctor X.Modules n).map ((pushforward s).map g)) :
    (homologyFunctor _ n).map ((derivedGlobalSections R X).map f) ≫
        (homologyDerivedGlobalSectionsIsoOfPushforward R s N e').hom =
      (homologyDerivedGlobalSectionsIsoOfPushforward R s M e).hom ≫
        (moduleSpecΓFunctor (R := .of R)).map g := by
  let a := (globalSectionsBaseFunctor R X).rightDerivedFunctorSingleSelfIso n
  let b := pushforwardCompGlobalSectionsBaseIso (R := R) s ≪≫ globalSectionsBaseSpecIso R
  exact (((derivedGlobalSections R X ⋙ homologyFunctor _ n).map_commSq (CommSq.mk h)).vert_comp
    ((CommSq.mk (a.hom.naturality ((pushforward s).map g))).vert_comp
      (CommSq.mk (b.hom.naturality g)))).w

end AlgebraicGeometry.Scheme.Modules

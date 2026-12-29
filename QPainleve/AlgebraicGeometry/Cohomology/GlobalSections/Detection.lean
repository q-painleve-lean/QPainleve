/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Affine
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Basic
import TauCeti.AlgebraicGeometry.Modules.Derived.Affine.Sections

/-! # Derived global sections detect vanishing in each degree on an affine scheme -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory TauCeti
open TauCeti.AlgebraicGeometry.Coherent TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- Passing from global functions to base scalars preserves and reflects exactness
of the complex of global sections. -/
theorem exactAt_map_globalSectionsBaseFunctor_iff {ι : Type*} {c : ComplexShape ι}
    (I : HomologicalComplex X.Modules c) (n : ι) :
    (((globalSectionsBaseFunctor R X).mapHomologicalComplex _).obj I).ExactAt n ↔
      (((sectionsFunctor (⊤ : X.Opens)).mapHomologicalComplex _).obj I).ExactAt n := by
  rw [Functor.mapHomologicalComplex_obj_exactAt_iff, Functor.mapHomologicalComplex_obj_exactAt_iff,
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact,
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  rfl

variable [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {K : DerivedCategory X.Modules}

/-- Compute the cohomology of derived global sections on any K-injective model. -/
def homologyDerivedGlobalSectionsIsoOfIsKInjective
    {I : CochainComplex X.Modules ℤ} [I.IsKInjective] (e : Q.obj I ≅ K) (n : ℤ) :
    (homologyFunctor _ n).obj ((derivedGlobalSections R X).obj K) ≅
      (((globalSectionsBaseFunctor R X).mapHomologicalComplex _).obj I).homology n :=
  (homologyFunctor _ n).mapIso ((derivedGlobalSections R X).mapIso e.symm ≪≫
    (globalSectionsBaseFunctor R X).rightDerivedFunctorObjIso I) ≪≫
    (homologyFunctorFactors _ n).app _

/-- A chain map representing a morphism on K-injective models computes its
action on the cohomology of derived global sections. -/
@[reassoc]
theorem homologyDerivedGlobalSectionsIsoOfIsKInjective_hom_naturality
    {L : DerivedCategory X.Modules} {I J : CochainComplex X.Modules ℤ}
    [I.IsKInjective] [J.IsKInjective] (e : Q.obj I ≅ K) (e' : Q.obj J ≅ L)
    (n : ℤ) (f : K ⟶ L) (g : I ⟶ J) (hg : f ≫ e'.inv = e.inv ≫ Q.map g) :
    (homologyFunctor _ n).map ((derivedGlobalSections R X).map f) ≫
        (homologyDerivedGlobalSectionsIsoOfIsKInjective R e' n).hom =
      (homologyDerivedGlobalSectionsIsoOfIsKInjective R e n).hom ≫
        HomologicalComplex.homologyMap
          (((globalSectionsBaseFunctor R X).mapHomologicalComplex _).map g) n := by
  let G := globalSectionsBaseFunctor R X
  have h := ((derivedGlobalSections R X).map_commSq (CommSq.mk hg)).vert_comp
    (CommSq.mk (G.rightDerivedFunctorObjIso_hom_naturality g))
  exact (((homologyFunctor _ n).map_commSq h).vert_comp
    (CommSq.mk ((homologyFunctorFactors _ n).hom.naturality
      ((G.mapHomologicalComplex _).map g)))).w

/-- Simplify the map given explicitly by a chain map between the two models. -/
@[reassoc (attr := simp↓)]
theorem homologyDerivedGlobalSectionsIsoOfIsKInjective_hom_map
    {L : DerivedCategory X.Modules} {I J : CochainComplex X.Modules ℤ}
    [I.IsKInjective] [J.IsKInjective] (e : Q.obj I ≅ K) (e' : Q.obj J ≅ L)
    (n : ℤ) (g : I ⟶ J) :
    (homologyFunctor _ n).map ((derivedGlobalSections R X).map (e.inv ≫ Q.map g ≫ e'.hom)) ≫
        (homologyDerivedGlobalSectionsIsoOfIsKInjective R e' n).hom =
      (homologyDerivedGlobalSectionsIsoOfIsKInjective R e n).hom ≫
        HomologicalComplex.homologyMap
          (((globalSectionsBaseFunctor R X).mapHomologicalComplex _).map g) n := by
  exact homologyDerivedGlobalSectionsIsoOfIsKInjective_hom_naturality R e e' n _ g (by simp)

/-- On an affine scheme, derived global sections detect vanishing of individual
quasi-coherent cohomology sheaves without any boundedness hypothesis. -/
theorem isZero_homology_of_isZero_homology_derivedGlobalSections [IsAffine X]
    (hK : DQCoh X K) (n : ℤ)
    (h : IsZero ((homologyFunctor _ n).obj ((derivedGlobalSections R X).obj K))) :
    IsZero ((homologyFunctor X.Modules n).obj K) := by
  let I := ((kInjectiveReplacement _).obj K).as
  let e : Q.obj I ≅ K := ((quotientCompQhIso _).app I).symm ≪≫
    (asIso (kInjectiveReplacementAdjunction _).counit).app K
  let a (i : ℤ) := (homologyFunctor _ i).mapIso e.symm ≪≫ (homologyFunctorFactors _ i).app I
  have hI (i : ℤ) : (I.homology i).IsQuasicoherent :=
    (Scheme.Modules.isQuasicoherent X).prop_of_iso (a i) (DQCoh.mem_iff.mp hK i)
  apply (a n).isZero_iff.mpr
  apply (HomologicalComplex.exactAt_iff_isZero_homology I n).mp
  apply exactAt_of_exactAt_map_sectionsFunctor hI
  rw [← exactAt_map_globalSectionsBaseFunctor_iff R, HomologicalComplex.exactAt_iff_isZero_homology]
  exact (homologyDerivedGlobalSectionsIsoOfIsKInjective R e n).isZero_iff.mp h

end AlgebraicGeometry.Scheme.Modules

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Basic
public import TauCeti.AlgebraicGeometry.Modules.Derived.GlobalSections
import QPainleve.Algebra.Homology.DerivedCategory.RightDerivedFunctor.KInjective
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Basic
import TauCeti.AlgebraicGeometry.Modules.Derived.Affine.Sections

/-! # Derived global sections detect vanishing in each degree on an affine scheme -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory TauCeti
open TauCeti.AlgebraicGeometry.Coherent TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

variable [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {K : DerivedCategory X.Modules}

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
  exact ((globalSectionsBaseFunctor R X).homologyRightDerivedFunctorIsoOfIsKInjective
    e n).isZero_iff.mp h

end AlgebraicGeometry.Scheme.Modules

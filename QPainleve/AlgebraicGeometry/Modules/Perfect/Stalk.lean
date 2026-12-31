/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Restriction.Derived.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Perfect.BaseChange
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocalBasis
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType

/-! # Perfect complexes on stalks -/

public section

open CategoryTheory DerivedCategory TauCeti TauCeti.DerivedDeRham

universe u w w'

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

/-- Strictly perfect complexes give perfect complexes over each stalk ring. -/
theorem isPerfect_linearStalkFunctor_Q_obj (x : X)
    [HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk x))]
    {P : CochainComplex X.Modules ℤ} (hP : isStrictlyPerfect X P) :
    IsPerfect (X.presheaf.stalk x) ((linearStalkFunctor x).mapDerivedCategory.obj (Q.obj P)) := by
  obtain ⟨hb, hf⟩ := (isStrictlyPerfect_iff P).mp hP
  let L := ((linearStalkFunctor x).mapHomologicalComplex (.up ℤ)).obj P
  have (i : ℤ) : Module.Finite (X.presheaf.stalk x) (L.X i) :=
    have := ((P.X i).isFiniteLocallyFree_iff_isLocallyFree_and_isFiniteType.mp (hf i)).2
    SheafOfModules.finite_stalk (R := X.sheaf) (P.X i) x
  have (i : ℤ) : Module.Projective (X.presheaf.stalk x) (L.X i) := by
    have : Module.Free (X.presheaf.stalk x) (L.X i) :=
      SheafOfModules.free_stalk_of_isFiniteLocallyFree (R := X.sheaf) (hf i) x
    infer_instance
  exact (CochainComplex.isPerfect_Q_obj L
    ((linearStalkFunctor x).bounded_mapHomologicalComplex hb)).of_iso
      ((linearStalkFunctor x).mapDerivedCategoryFactors.app P).symm

/-- The derived stalk of a perfect complex is perfect over the local ring. -/
theorem isPerfect_linearStalkFunctor_obj (x : X)
    [HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk x))]
    {K : DerivedCategory X.Modules} (hK : isPerfect X K) :
    IsPerfect (X.presheaf.stalk x) ((linearStalkFunctor x).mapDerivedCategory.obj K) := by
  obtain ⟨V, j, hj, ⟨y, rfl⟩, P, hP, ⟨e⟩⟩ :=
    (isPerfect_iff_exists_isOpenImmersion K).mp hK x
  let := HasDerivedCategory.standard V.Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} (V.presheaf.stalk y))
  let f := (inv (j.stalkMap y)).hom
  let L := (linearStalkFunctor (j y)).mapDerivedCategory.obj K
  have hp : IsPerfect (V.presheaf.stalk y)
      ((ModuleCat.restrictScalars f).mapDerivedCategory.obj L) :=
    (isPerfect_linearStalkFunctor_Q_obj y hP).of_iso
      ((linearStalkFunctor y).mapDerivedCategory.mapIso e ≪≫
        (derivedRestrictLinearStalkIso j y).app K)
  let E := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u}
    (asIso (j.stalkMap y)).symm.commRingCatIsoToRingEquiv
  have : (ModuleCat.restrictScalars.{u} f).mapDerivedCategory.IsEquivalence :=
    E.mapDerivedCategory.isEquivalence_functor
  exact (hp.baseChange f (derivedExtendScalars f) (derivedExtendScalarsCounit f)).of_iso
    (asIso ((derivedExtendScalarsAdj f).counit.app L))

end AlgebraicGeometry.Scheme.Modules

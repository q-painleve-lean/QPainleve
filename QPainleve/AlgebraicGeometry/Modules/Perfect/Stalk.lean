/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Restriction.LinearStalk
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Perfect.BaseChange
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocalBasis

/-! # Perfect complexes on stalks -/

public section

open CategoryTheory DerivedCategory TauCeti TauCeti.DerivedDeRham

universe u w w' w'' w'''

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

/-- Strictly perfect complexes give perfect complexes over each stalk ring. -/
theorem isPerfect_linearStalkFunctor_Q_obj (x : X)
    [HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk x))]
    {P : CochainComplex X.Modules ℤ} (hP : isStrictlyPerfect X P) :
    IsPerfect (X.presheaf.stalk x) ((linearStalkFunctor x).mapDerivedCategory.obj (Q.obj P)) := by
  obtain ⟨hb, hf⟩ := (isStrictlyPerfect_iff P).mp hP
  obtain ⟨a, b, ha, hb⟩ := (CochainComplex.bounded_iff _ _).mp
    ((linearStalkFunctor x).bounded_mapHomologicalComplex hb)
  refine (DerivedCategory.isPerfect_iff _).mpr
    ⟨_, a, b, ha, hb, fun i ↦ ?_, fun i ↦ ?_,
      ⟨((linearStalkFunctor x).mapDerivedCategoryFactors.app P).symm⟩⟩
  · exact SheafOfModules.finite_stalk_of_isFiniteLocallyFree (R := X.sheaf) (hf i) x
  · have : Module.Free (X.presheaf.stalk x) ((P.X i).presheaf.stalk x) :=
      SheafOfModules.free_stalk_of_isFiniteLocallyFree (R := X.sheaf) (hf i) x
    exact inferInstanceAs (Module.Projective (X.presheaf.stalk x) ((P.X i).presheaf.stalk x))

/-- Taking the derived stalk after an open restriction amounts to transporting the
original derived stalk across the isomorphism of local rings. -/
noncomputable def derivedRestrictLinearStalkIso [HasDerivedCategory.{w'} Y.Modules]
    (j : Y ⟶ X) [IsOpenImmersion j] (y : Y)
    [HasDerivedCategory.{w''} (ModuleCat.{u} (X.presheaf.stalk (j y)))]
    [HasDerivedCategory.{w'''} (ModuleCat.{u} (Y.presheaf.stalk y))] :
    j.derivedRestrict ⋙ (linearStalkFunctor y).mapDerivedCategory ≅
      (linearStalkFunctor (j y)).mapDerivedCategory ⋙
        (ModuleCat.restrictScalars (inv (j.stalkMap y)).hom).mapDerivedCategory :=
  (restrictFunctor j).mapDerivedCategoryCompIso _ ≪≫
    NatIso.mapDerivedCategory (restrictLinearStalkNatIso j y) ≪≫
      ((linearStalkFunctor (j y)).mapDerivedCategoryCompIso _).symm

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
  have he : (ModuleCat.restrictScalars.{u} f).IsEquivalence :=
    ModuleCat.restrictScalars_isEquivalence_of_ringEquiv
      (asIso (j.stalkMap y)).symm.commRingCatIsoToRingEquiv
  let F := ModuleCat.restrictScalars.{u} f
  have : F.asEquivalence.functor.Additive := inferInstanceAs F.Additive
  have : F.asEquivalence.inverse.Additive :=
    F.asEquivalence.inverse.additive_of_preserves_binary_products
  have : (ModuleCat.restrictScalars.{u} f).mapDerivedCategory.IsEquivalence :=
    F.asEquivalence.mapDerivedCategory.isEquivalence_functor
  exact (hp.baseChange f (derivedExtendScalars f) (derivedExtendScalarsCounit f)).of_iso
    (asIso ((derivedExtendScalarsAdj f).counit.app L))

end AlgebraicGeometry.Scheme.Modules

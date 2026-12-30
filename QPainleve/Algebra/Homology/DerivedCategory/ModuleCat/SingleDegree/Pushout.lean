/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Pushout
import QPainleve.Algebra.Homology.DerivedCategory.ExactFunctor.Single.Degree
import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Comparison

/-!
# Comparing extensions of a module flat over the base of a pushout
-/

public section

open CategoryTheory TauCeti ModuleCat

universe u w' w₂

namespace DerivedCategory

variable (R A S B : Type u) [CommRing R] [CommRing A] [CommRing S] [CommRing B]
  [Algebra R A] [Algebra R S] [Algebra R B] [Algebra A B] [Algebra S B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R A S B]
  [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
  (j : ℤ)

local notation "F" => ModuleCat.restrictScalars (algebraMap R A)
local notation "G" => ModuleCat.restrictScalars (algebraMap S B)

include S in
/-- For a flat algebra, a module flat over its base computes its own
derived extension across a pushout, without flatness over the algebra. -/
theorem isIso_derivedExtendScalarsSingleHom_of_flat [Module.Flat R A]
    (M : ModuleCat.{u} A) [Module.Flat R ((F).obj M)] :
    IsIso (((algebraMap A B).derivedExtendScalarsSingleHom j).app M) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  let := HasDerivedCategory.standard (ModuleCat.{u} S)
  let e := (derivedRestrictExtendPushoutIso R A S B (.inl inferInstance)).symm.app
    ((singleFunctor (ModuleCat A) j).obj M) ≪≫
      (derivedExtendScalars (algebraMap R S)).mapIso
        (((F).mapDerivedCategorySingleFunctor j).app M) ≪≫
      (algebraMap R S).derivedExtendScalarsSingleIso ((F).obj M) j
  obtain ⟨N, _, ⟨i⟩⟩ :=
    ((G).exists_iso_singleFunctor_mapDerivedCategory_obj_iff ⊤ _ j).mp
      ⟨_, trivial, ⟨e⟩⟩
  exact (algebraMap A B).isIso_derivedExtendScalarsSingleHom_of_iso M j i

end DerivedCategory

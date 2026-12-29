/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Total
public import QPainleve.AlgebraicGeometry.IdealSheaf.Pullback.Derived

/-! # The exceptional sheaves of a tower are derived pullbacks of the normal lines -/

public noncomputable section

open DerivedCategory

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData LineBundleClass

universe u v w

namespace TauCeti.AlgebraicGeometry.BlowupTower

variable {X Y : Scheme.{u}} {n : ℕ}

/-- The normal line on the total transform at stage `j`, viewed on the final model. -/
def exceptionalSheaf (T : BlowupTower X n Y) (j : Fin n) : Y.Modules :=
  (T.totalExceptional j).property.normalPushforward

theorem exceptionalSheaf_def (T : BlowupTower X n Y) (j : Fin n) :
    T.exceptionalSheaf j = (T.totalExceptional j).property.normalPushforward := (rfl)

@[simp] theorem exceptionalSheaf_snoc_last (T : BlowupTower X n Y) (I : Y.IdealSheafData) :
    (T.snoc I).exceptionalSheaf (Fin.last n) =
      I.isEffectiveCartier_comap_blowupToBase.normalPushforward := by
  simp [exceptionalSheaf_def]

/-- At an earlier stage, the sheaf is the normal line of the pulled-back divisor. -/
@[simp] theorem exceptionalSheaf_snoc_castSucc (T : BlowupTower X n Y) (I : Y.IdealSheafData)
    (j : Fin n) :
    (T.snoc I).exceptionalSheaf j.castSucc =
      ((T.totalExceptional j).property.comap_blowupToBase I).normalPushforward := by
  simp [exceptionalSheaf_def]

/-- Passing to the next blowup pulls back each earlier sheaf in the derived sense. -/
def derivedPullbackExceptionalSheafIso (T : BlowupTower X n Y) (I : Y.IdealSheafData)
    [HasDerivedCategory.{v} Y.Modules] [HasDerivedCategory.{w} I.blowup.Modules]
    (j : Fin n) (d : ℤ) :
    I.blowupToBase.derivedPullback.obj ((singleFunctor _ d).obj (T.exceptionalSheaf j)) ≅
      (singleFunctor _ d).obj ((T.snoc I).exceptionalSheaf j.castSucc) :=
  eqToIso (congrArg (fun M ↦ I.blowupToBase.derivedPullback.obj ((singleFunctor _ d).obj M))
    (T.exceptionalSheaf_def j)) ≪≫
    derivedPullbackNormalIsoOfEq I.blowupToBase (T.totalExceptional j).property d
      ((T.snoc I).totalExceptional j.castSucc).property (by rw [totalExceptional_snoc_castSucc]) ≪≫
    eqToIso (congrArg (singleFunctor _ d).obj ((T.snoc I).exceptionalSheaf_def j.castSucc).symm)

theorem derivedPullbackExceptionalSheafIso_eq (T : BlowupTower X n Y) (I : Y.IdealSheafData)
    [HasDerivedCategory.{v} Y.Modules] [HasDerivedCategory.{w} I.blowup.Modules]
    (j : Fin n) (d : ℤ) :
    derivedPullbackExceptionalSheafIso T I j d =
      eqToIso (congrArg (fun M ↦ I.blowupToBase.derivedPullback.obj ((singleFunctor _ d).obj M))
        (T.exceptionalSheaf_def j)) ≪≫
        derivedPullbackNormalIsoOfEq I.blowupToBase (T.totalExceptional j).property d
          ((T.snoc I).totalExceptional j.castSucc).property
            (by rw [totalExceptional_snoc_castSucc]) ≪≫
        eqToIso (congrArg (singleFunctor _ d).obj
          ((T.snoc I).exceptionalSheaf_def j.castSucc).symm) := (rfl)

end TauCeti.AlgebraicGeometry.BlowupTower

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
abbrev exceptionalSheaf (T : BlowupTower X n Y) (j : Fin n) : Y.Modules :=
  (T.totalExceptional j).property.normalPushforward

@[simp] theorem exceptionalSheaf_snoc_last (T : BlowupTower X n Y) (I : Y.IdealSheafData) :
    (T.snoc I).exceptionalSheaf (Fin.last n) =
      I.isEffectiveCartier_comap_blowupToBase.normalPushforward := by
  simp [exceptionalSheaf]

/-- Passing to the next blowup pulls back each earlier sheaf in the derived sense. -/
def derivedPullbackExceptionalSheafIso (T : BlowupTower X n Y) (I : Y.IdealSheafData)
    [HasDerivedCategory.{v} Y.Modules] [HasDerivedCategory.{w} I.blowup.Modules]
    (j : Fin n) (d : ℤ) :
    I.blowupToBase.derivedPullback.obj ((singleFunctor _ d).obj (T.exceptionalSheaf j)) ≅
      (singleFunctor _ d).obj ((T.snoc I).exceptionalSheaf j.castSucc) :=
  derivedPullbackNormalIsoOfEq I.blowupToBase (T.totalExceptional j).property d
    ((T.snoc I).totalExceptional j.castSucc).property (by rw [totalExceptional_snoc_castSucc])

theorem derivedPullbackExceptionalSheafIso_eq (T : BlowupTower X n Y) (I : Y.IdealSheafData)
    [HasDerivedCategory.{v} Y.Modules] [HasDerivedCategory.{w} I.blowup.Modules]
    (j : Fin n) (d : ℤ) :
    derivedPullbackExceptionalSheafIso T I j d =
      derivedPullbackNormalIsoOfEq I.blowupToBase (T.totalExceptional j).property d
        ((T.snoc I).totalExceptional j.castSucc).property
        (by rw [totalExceptional_snoc_castSucc]) := (rfl)

end TauCeti.AlgebraicGeometry.BlowupTower

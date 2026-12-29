/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Tower.Picard

/-! # The total exceptional divisors of a blowup tower -/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData LineBundleClass

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

variable {X Y : Scheme.{u}} {n : ℕ}

/-- The actual total transform of the exceptional divisor created at a stage,
pulled back through every subsequent blowup. -/
def totalExceptional : {n : ℕ} → {Y : Scheme.{u}} → BlowupTower X n Y →
    Fin n → {I : Y.IdealSheafData // I.IsEffectiveCartier}
  | _, _, .nil => Fin.elim0
  | _, _, .snoc T I =>
    Fin.snoc (fun j ↦ ⟨(T.totalExceptional j).val.comap I.blowupToBase,
      (T.totalExceptional j).property.comap_blowupToBase I⟩)
      ⟨_, I.isEffectiveCartier_comap_blowupToBase⟩

@[simp] theorem totalExceptional_snoc_castSucc
    (T : BlowupTower X n Y) (I : Y.IdealSheafData) (j : Fin n) :
    (T.snoc I).totalExceptional j.castSucc =
      ⟨(T.totalExceptional j).val.comap I.blowupToBase,
        (T.totalExceptional j).property.comap_blowupToBase I⟩ :=
  Fin.snoc_castSucc _ _ j

@[simp] theorem totalExceptional_snoc_last (T : BlowupTower X n Y) (I : Y.IdealSheafData) :
    (T.snoc I).totalExceptional (Fin.last n) =
      ⟨_, I.isEffectiveCartier_comap_blowupToBase⟩ :=
  Fin.snoc_last _ _

/-- The total transform represents the corresponding exceptional Picard class. -/
@[simp] theorem mk_dual_totalExceptional (T : BlowupTower X n Y) (j : Fin n) :
    mk (T.totalExceptional j).property.toInvertibleSheaf.dual = T.exceptionalClass j := by
  rw [← inv_mk]
  induction T with
  | nil => exact Fin.elim0 j
  | snoc T I ih =>
    induction j using Fin.lastCases with
    | last =>
      rw [totalExceptional_snoc_last, exceptionalClass_snoc_last]
      exact I.blowupExceptionalClass_def.symm
    | cast j =>
      rw [totalExceptional_snoc_castSucc, exceptionalClass_snoc_castSucc, ← ih j, pullback_inv]
      exact congrArg Inv.inv
        ((T.totalExceptional j).property.pullback_mk_toInvertibleSheaf
          ((T.totalExceptional j).property.comap_blowupToBase I)).symm

end TauCeti.AlgebraicGeometry.BlowupTower

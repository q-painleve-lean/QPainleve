/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.IsoLocus.Basic

import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity

/-!
# Scheme-theoretic density throughout a blowup tower

Any lift of a quasi-compact schematically dominant morphism through a blowup
tower is schematically dominant. The source may meet any of the centers.
The proof restricts to the complement of the center at each step.
-/

public section

open AlgebraicGeometry CategoryTheory
open Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

variable {X Y U : Scheme.{u}} {n : ℕ}

/-- A lift through a blowup tower of a quasi-compact schematically dominant
morphism is schematically dominant, even if its image meets the centers. -/
theorem isSchemeTheoreticallyDominant_of_comp_toBase (T : BlowupTower X n Y)
    (k : U ⟶ Y) [QuasiCompact (k ≫ T.toBase)] [IsSchemeTheoreticallyDominant (k ≫ T.toBase)] :
    IsSchemeTheoreticallyDominant k := by
  induction T with
  | nil =>
    simp only [toBase_nil, Category.comp_id] at *
    assumption
  | snoc T I ih =>
    have hq : QuasiCompact ((k ≫ I.blowupToBase) ≫ T.toBase) := by
      rw [Category.assoc, ← toBase_snoc]
      infer_instance
    have hd : IsSchemeTheoreticallyDominant ((k ≫ I.blowupToBase) ≫ T.toBase) := by
      rw [Category.assoc, ← toBase_snoc]
      infer_instance
    have := ih (k ≫ I.blowupToBase)
    have := QuasiCompact.of_comp (k ≫ I.blowupToBase) T.toBase
    let p := k ≫ I.blowupToBase
    let V := I.support.compl
    have : IsSchemeTheoreticallyDominant (p ∣_ V) :=
      .of_isPullback (isPullback_morphismRestrict p V).flip
    have : IsSchemeTheoreticallyDominant (I.blowupToBase ⁻¹ᵁ V).ι := by
      dsimp only [V]
      rw [← I.compl_support_comap]
      exact I.isEffectiveCartier_comap_blowupToBase.isSchemeTheoreticallyDominant_support_compl_ι
    refine @IsSchemeTheoreticallyDominant.of_comp _ _ _ (p ⁻¹ᵁ V).ι k ?_
    rw [I.eq_comp_inv_blowupToBase_restrict_compl_support ((p ⁻¹ᵁ V).ι ≫ k)
      (p ∣_ V) (by rw [Category.assoc]; exact (morphismRestrict_ι p V).symm)]
    infer_instance

end TauCeti.AlgebraicGeometry.BlowupTower

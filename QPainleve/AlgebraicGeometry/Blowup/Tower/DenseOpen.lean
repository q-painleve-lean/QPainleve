/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.IsoLocus.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor

/-!
# Scheme-theoretic density throughout a blowup tower

An open avoiding every projected center lifts uniquely through a blowup tower.
For a quasi-compact schematically dense open, the lifted open stays schematically
dense. No reducedness hypothesis is needed.
-/

public section

open AlgebraicGeometry CategoryTheory
open Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

variable {X Y Z U : Scheme.{u}} {n : ℕ}

/-- The projections of arbitrary ideal-sheaf blowups are separated, so a
lift of a quasi-compact map through a tower is again quasi-compact. -/
instance isSeparated_toBase (T : BlowupTower X n Y) : IsSeparated T.toBase := by
  induction T with
  | nil => rw [toBase_nil]; infer_instance
  | snoc T I ih => rw [toBase_snoc]; infer_instance

/-- A morphism missing the projected centers lands in the isomorphism locus
of the tower. -/
theorem range_subset_isoLocus_toBase (T : BlowupTower X n Y) (j : U ⟶ X)
    (hj : Disjoint (Set.range j) T.projectedCenterSupports) :
    Set.range j ⊆ T.toBase.isoLocus := by
  intro x hx
  exact T.toBase.mem_isoLocus_iff_notMem_centre.mpr fun hc ↦
    Set.disjoint_left.mp hj hx (T.centre_toBase_subset_projectedCenterSupports hc)

/-- A marking disjoint from all projected centers has exactly one lift.
The input map need not be an open immersion. -/
theorem existsUnique_lift_of_disjoint_projectedCenterSupports (T : BlowupTower X n Y)
    (j : U ⟶ X) (hj : Disjoint (Set.range j) T.projectedCenterSupports) :
    ∃! k : U ⟶ Y, k ≫ T.toBase = j := by
  have hr := T.range_subset_isoLocus_toBase j hj
  exact ⟨_, T.toBase.liftOfRangeSubsetIsoLocus_comp j hr,
    fun k hk ↦ T.toBase.eq_liftOfRangeSubsetIsoLocus hr k hk⟩

/-- A quasi-compact schematically dense marking stays schematically dense on
lifting through a tower whose projected centers it avoids. -/
theorem isSchemeTheoreticallyDominant_of_comp_toBase (T : BlowupTower X n Y)
    (k : U ⟶ Y) [QuasiCompact (k ≫ T.toBase)] [IsSchemeTheoreticallyDominant (k ≫ T.toBase)]
    (hk : Disjoint (Set.range (k ≫ T.toBase)) T.projectedCenterSupports) :
    IsSchemeTheoreticallyDominant k := by
  induction T with
  | nil =>
    simp only [toBase_nil, Category.comp_id] at *
    assumption
  | snoc T I ih =>
    rw [projectedCenterSupports_snoc, toBase_snoc, ← Category.assoc, Set.disjoint_union_right] at hk
    have hq : QuasiCompact ((k ≫ I.blowupToBase) ≫ T.toBase) := by
      rw [Category.assoc, ← toBase_snoc]
      infer_instance
    have hd : IsSchemeTheoreticallyDominant ((k ≫ I.blowupToBase) ≫ T.toBase) := by
      rw [Category.assoc, ← toBase_snoc]
      infer_instance
    have := ih (k ≫ I.blowupToBase) hk.1
    have := QuasiCompact.of_comp (k ≫ I.blowupToBase) T.toBase
    have he : (I.comap (k ≫ I.blowupToBase)).IsEffectiveCartier := by
      rw [(comap_eq_top_iff I _).mpr ?_]
      · exact isEffectiveCartier_top U
      rw [eq_top_iff]
      intro x _
      exact fun hx ↦ Set.disjoint_left.mp hk.2 ⟨x, rfl⟩ ⟨_, hx, rfl⟩
    rw [I.eq_blowupLift he (g := k) rfl]
    exact I.isSchemeTheoreticallyDominant_blowupLift _ he

end TauCeti.AlgebraicGeometry.BlowupTower

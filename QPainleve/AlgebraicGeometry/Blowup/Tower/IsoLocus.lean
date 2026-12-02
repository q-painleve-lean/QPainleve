/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Centres
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

import TauCeti.AlgebraicGeometry.Blowup.Modification
import QPainleve.AlgebraicGeometry.Blowup.Point.Fiber
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import QPainleve.AlgebraicGeometry.Morphisms.IsoLocus

/-!
# The isomorphism locus of a closed point tower on a smooth surface

The projection is an isomorphism precisely away from the images of the successive centers.
This criterion counts the images of infinitely near centers in the same way as proper centers.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData

universe u

namespace QPainleve.BlowupTower.IsClosedPointTower

private theorem range_baseCenter_snoc {X W : Scheme.{u}} {n : ℕ} {U : BlowupTower X n W}
    {I : W.IdealSheafData} (hU : IsClosedPointTower X U) (p : W) (hp : IsClosed ({p} : Set W))
    (hI : I = (W.fromSpecResidueField p).ker) :
    Set.range (hU.snoc p hp hI).baseCenter = insert (U.toBase p) (Set.range hU.baseCenter) := by
  have hcenters : (hU.snoc p hp hI).baseCenter = Fin.snoc hU.baseCenter (U.toBase p) := by
    funext j
    refine Fin.lastCases ?_ (fun l ↦ ?_) j
    · simp only [baseCenter_snoc_last, lastCenter_eq _ p hp hI, Fin.snoc_last]
    · simp only [baseCenter_snoc_castSucc, Fin.snoc_castSucc]
  rw [hcenters, Fin.range_snoc]

/-- Every point outside the projected closed centers has an isomorphism neighborhood. -/
theorem centre_toBase_subset_range_baseCenter {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    {n : ℕ} {T : BlowupTower X n Y} (hT : IsClosedPointTower X T) :
    T.toBase.centre ⊆ Set.range hT.baseCenter := by
  induction hT with
  | nil => simp only [toBase_nil, (Scheme.Hom.centre_eq_empty_iff (𝟙 X)).mpr inferInstance,
      Set.empty_subset]
  | @snoc n W U I hU p hp hI ih =>
    have := U.isProper_toBase
    have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian U.toBase
    have hs : (I.support : Set W) = {p} := by
      rw [hI, W.support_ker_fromSpecResidueField_of_isClosed hp]
    rw [toBase_snoc, range_baseCenter_snoc hU p hp hI, Set.insert_eq, Set.union_comm]
    refine (Scheme.Hom.centre_comp_subset _ _).trans (Set.union_subset_union ih ?_)
    simpa only [hs, Set.image_singleton] using
      Set.image_mono (f := U.toBase) I.centre_blowupToBase_subset

/-- The centre of a closed point blowup tower on a smooth surface is exactly the set of
projected centers. -/
theorem centre_toBase_eq_range_baseCenter {k : Type u} [Field k] [PerfectField k]
    {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y} (hT : IsClosedPointTower X T)
    (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f] :
    T.toBase.centre = Set.range hT.baseCenter := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  induction hT with
  | nil =>
    rw [toBase_nil, (Scheme.Hom.centre_eq_empty_iff (𝟙 X)).mpr inferInstance, Set.range_eq_empty]
  | @snoc n W U I hU p hp hI ih =>
    let s := U.toBase ≫ f
    have : SmoothOfRelativeDimension 2 s := hU.smoothOfRelativeDimension f
    have : Smooth s := SmoothOfRelativeDimension.smooth 2 s
    have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian s
    have : IsRegular W := IsRegular.of_smooth s
    have : IsProper U.toBase := U.isProper_toBase
    obtain ⟨hsurj, hc⟩ : Surjective I.blowupToBase ∧ I.blowupToBase.centre = {p} :=
      hI ▸ s.surjective_and_centre_blowupToBase_of_closedPoint hp
    rw [toBase_snoc, Scheme.Hom.centre_comp, ih, hc, Set.image_singleton, range_baseCenter_snoc hU p hp hI,
      Set.insert_eq, Set.union_comm]

end QPainleve.BlowupTower.IsClosedPointTower

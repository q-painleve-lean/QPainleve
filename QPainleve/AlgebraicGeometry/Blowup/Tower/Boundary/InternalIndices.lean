/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.StrictTransform.Branches.NodalContraction
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Nodal.Basic
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Complexity

import QPainleve.AlgebraicGeometry.Blowup.Point.BoundaryPrimes
import QPainleve.AlgebraicGeometry.Blowup.Tower.Projective
import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.BoundaryPrimes
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Boundary complexity along mixed point blowup towers

A reduced anticanonical boundary determines a boundary at each stage of a
point blowup tower by schematic image. Each blowup increases the complexity
by one precisely when the exceptional curve is omitted from that stage's
boundary. This gives an indexed count of the internal steps, including
blowups at infinitely near points.

See [Friedman, *On the geometry of anticanonical pairs*, Lemmas 1.2 and 2.2][Friedman]
for the charge and its behavior under interior and corner blowups.

[Friedman]: https://arxiv.org/abs/1502.02560
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData LineBundleClass

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

open QPainleve

variable {X Y : Scheme.{u}} {n : ℕ}

open Classical in
/-- The indices of steps whose exceptional support is omitted by the schematic
image of the top boundary on the surface created by that step. For a reduced
anticanonical boundary on a closed-point tower, these are the internal blowups. -/
def internalBlowupIndices : {n : ℕ} → {Y : Scheme.{u}} →
    BlowupTower X n Y → Y.IdealSheafData → Finset (Fin n)
  | _, _, .nil, _ => ∅
  | _, _, .snoc T I, B =>
    let earlier := (T.internalBlowupIndices (B.map I.blowupToBase)).map Fin.castSuccEmb
    if (I.comap I.blowupToBase).support ≤ B.support then earlier
    else insert (Fin.last _) earlier

/-- An empty tower has no internal blowups. -/
@[simp]
theorem internalBlowupIndices_nil (B : X.IdealSheafData) :
    (nil (X := X)).internalBlowupIndices B = ∅ :=
  (rfl)

open Classical in
/-- Appending a blowup leaves the previous indices of the schematic image intact
and adds the new index precisely when the exceptional support is omitted. -/
theorem internalBlowupIndices_snoc (T : BlowupTower X n Y) (I : Y.IdealSheafData)
    (B : I.blowup.IdealSheafData) :
    (T.snoc I).internalBlowupIndices B =
      let earlier := (T.internalBlowupIndices (B.map I.blowupToBase)).map Fin.castSuccEmb
      if (I.comap I.blowupToBase).support ≤ B.support then earlier
      else insert (Fin.last n) earlier :=
  (rfl)

/-- The internal indices before the last blowup are read from the schematic image. -/
@[simp]
theorem castSucc_mem_internalBlowupIndices_snoc {T : BlowupTower X n Y} {I : Y.IdealSheafData}
    {B : I.blowup.IdealSheafData} (j : Fin n) :
    j.castSucc ∈ (T.snoc I).internalBlowupIndices B ↔
      j ∈ T.internalBlowupIndices (B.map I.blowupToBase) := by
  rw [internalBlowupIndices_snoc]
  split <;> simp [Finset.mem_map, Fin.castSucc_ne_last]

/-- The last step is internal exactly when its exceptional support is omitted. -/
@[simp]
theorem last_mem_internalBlowupIndices_snoc {T : BlowupTower X n Y} {I : Y.IdealSheafData}
    {B : I.blowup.IdealSheafData} :
    Fin.last n ∈ (T.snoc I).internalBlowupIndices B ↔
      ¬ (I.comap I.blowupToBase).support ≤ B.support := by
  rw [internalBlowupIndices_snoc]
  split <;> simp only [*, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_ne_last,
    and_false, exists_false, Finset.mem_insert, or_false, not_true, not_false_eq_true]

open Classical in
private theorem card_internalBlowupIndices_snoc (T : BlowupTower X n Y) (I : Y.IdealSheafData)
    (B : I.blowup.IdealSheafData) :
    ((T.snoc I).internalBlowupIndices B).card =
      (T.internalBlowupIndices (B.map I.blowupToBase)).card +
        if (I.comap I.blowupToBase).support ≤ B.support then 0 else 1 := by
  rw [internalBlowupIndices_snoc]
  split <;> simp [Finset.mem_map, Fin.castSucc_ne_last]

variable (k : Type u) [Field k] [X.Over (Spec (.of k))]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]

local notation "S" => Spec (CommRingCat.of k)
local notation "g[" X "]" => (X ↘ S)
local notation "K(" X ")" => mk (Scheme.canonicalBundle k X 2)

variable [PerfectField k] in
private theorem canonicalBundle_snoc {U : BlowupTower X n Y} {I : Y.IdealSheafData}
    (hT : IsClosedPointTower X (U.snoc I))
    (hs : SmoothOfRelativeDimension 2 (I.blowupToBase ≫ U.toBase ≫ g[X])) :
    @Scheme.canonicalBundle k _ I.blowup ⟨(U.snoc I).toBase ≫ g[X]⟩ 2
        (hT.smoothOfRelativeDimension g[X]) =
      @Scheme.canonicalBundle k _ I.blowup ⟨I.blowupToBase ≫ U.toBase ≫ g[X]⟩ 2 hs := by
  apply ObjectProperty.FullSubcategory.ext
  exact (@Scheme.canonicalBundle_obj k _ I.blowup ⟨(U.snoc I).toBase ≫ g[X]⟩ 2
    (hT.smoothOfRelativeDimension g[X])).trans
    ((congrArg (fun f ↦ differentialForms k f 2) (by rw [toBase_snoc, Category.assoc])).trans
      (@Scheme.canonicalBundle_obj k _ I.blowup ⟨I.blowupToBase ≫ U.toBase ≫ g[X]⟩ 2 hs).symm)

section Complexity

variable [PerfectField k] [IsIntegral X] [IsNoetherian X]

/-- For a reduced anticanonical boundary, every step contributes either a new
boundary prime or an internal index. The schematic image remains Cartier. -/
theorem IsClosedPointTower.ncard_boundaryPrimes_add_card_internalBlowupIndices
    {T : BlowupTower X n Y} (hT : IsClosedPointTower X T)
    {B : Y.IdealSheafData} [IsReduced B.subscheme] (hB : B.IsEffectiveCartier) :
    let : Y.Over S := ⟨T.toBase ≫ g[X]⟩
    let : SmoothOfRelativeDimension 2 g[Y] := hT.smoothOfRelativeDimension g[X]
    mk hB.toInvertibleSheaf = K(Y) →
    (B.map T.toBase).IsEffectiveCartier ∧
      B.boundaryPrimes.ncard + (T.internalBlowupIndices B).card =
        (B.map T.toBase).boundaryPrimes.ncard + n := by
  induction hT with
  | nil => simp [hB]
  | @snoc m W U I hU p hp hI ih =>
    have hcenter := hI.trans (W.ker_fromSpecResidueField_eq_vanishingIdeal p)
    subst hcenter
    let I := vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)
    let : W.Over S := ⟨U.toBase ≫ g[X]⟩
    let : SmoothOfRelativeDimension 2 g[W] := hU.smoothOfRelativeDimension g[X]
    let : IsIntegral W := hU.isIntegral (g[X])
    let : IsNoetherian W := U.isNoetherian
    dsimp only
    intro hcan
    rw [canonicalBundle_snoc k (hU.snoc p hp hI)
      (smoothOfRelativeDimension_blowup_closed_point g[W] hp)] at hcan
    obtain ⟨hD, hred, hcanD, htotal, hcases⟩ :=
      hB.anticanonical_boundary_point_blowdown k hp hcan
    let D := B.map I.blowupToBase
    have hpD : p ∈ D.support := (D.one_le_stalkOrder_iff p).mp
      (by
        rcases hcases with ⟨h, -⟩ | ⟨h, -⟩
        · exact h.ge
        · exact one_le_two.trans h.ge)
    let : IsReduced D.subscheme := hred
    obtain ⟨himage, hprev⟩ := ih hD hcanD
    have hstep := (D.ncard_boundaryPrimes_of_totalTransform g[W] hp hpD hD (B := ·))
    rw [← hI] at hstep
    have hcount := hstep B hB htotal
    rw [toBase_snoc, map_comp, card_internalBlowupIndices_snoc]
    refine ⟨himage, ?_⟩
    rw [add_comm (U.internalBlowupIndices _).card, ← add_assoc, hcount, add_right_comm,
      hprev, add_assoc]

/-- The complexity of a reduced anticanonical boundary exceeds the complexity
of its schematic image by the number of internal steps, even when internal
and boundary blowups are interleaved. -/
theorem IsClosedPointTower.hasBoundaryComplexity_iff_of_internalBlowupIndices
    {T : BlowupTower X n Y} (hT : IsClosedPointTower X T)
    {B : Y.IdealSheafData} [IsReduced B.subscheme] (hB : B.IsEffectiveCartier) :
    let : Y.Over S := ⟨T.toBase ≫ g[X]⟩
    let : SmoothOfRelativeDimension 2 g[Y] := hT.smoothOfRelativeDimension g[X]
    mk hB.toInvertibleSheaf = K(Y) →
    ∀ q, B.HasBoundaryComplexity (q + (T.internalBlowupIndices B).card) ↔
      (B.map T.toBase).HasBoundaryComplexity q := by
  intro _ _ hcan
  have : IsNoetherian Y := T.isNoetherian
  have : IsIntegral Y := hT.isIntegral g[X]
  obtain ⟨hD, hcount⟩ := hT.ncard_boundaryPrimes_add_card_internalBlowupIndices k hB hcan
  have : Smooth g[X] := SmoothOfRelativeDimension.smooth 2 _
  have : IsRegular X := IsRegular.of_smooth g[X]
  apply (hT.isRegularPointTower g[X]).hasBoundaryComplexity_iff_of_encard
  rw [← hD.finite_boundaryPrimes.cast_ncard_eq, ← hB.finite_boundaryPrimes.cast_ncard_eq,
    ← Nat.cast_add, ← Nat.cast_add, hcount]

end Complexity

variable [IsAlgClosed k] [NeZero (2 : k)] [IsIntegral X] [X.IsProjectiveOver k]

/-- If every exceptional curve belongs to the boundary at the stage where it
is contracted, a specified closed-point contraction of a nodal anticanonical
boundary is a nodal tower. The boundary upstairs is the reduced total transform. -/
theorem IsClosedPointTower.isNodalBoundaryTower_of_internalBlowupIndices_eq_empty
    {T : BlowupTower X n Y} (hT : IsClosedPointTower X T)
    {B : Y.IdealSheafData} (hB : B.IsEffectiveCartier)
    (hnodal : AtWorstNodalOfRelativeDimensionOne (B.subschemeι ≫ T.toBase ≫ g[X]))
    (hindices : T.internalBlowupIndices B = ∅) :
    let : Y.Over S := ⟨T.toBase ≫ g[X]⟩
    let : SmoothOfRelativeDimension 2 g[Y] := hT.smoothOfRelativeDimension g[X]
    mk hB.toInvertibleSheaf = K(Y) →
    IsNodalBoundaryTower (B.map T.toBase) g[X] (𝟙 X) T ∧
      ((B.map T.toBase).comap T.toBase).radical = B := by
  have : Smooth g[X] := SmoothOfRelativeDimension.smooth 2 _
  have : IsNoetherian X := isNoetherian_of_finiteType g[X]
  induction hT with
  | nil =>
    intro _ _ _
    rw [toBase_nil, map_id, comap_id]
    exact ⟨.nil, B.isReduced_subscheme_iff_radical_eq.mp hnodal.isReduced⟩
  | @snoc m W U I hU p hp hI ih =>
    have hcenter := hI.trans (W.ker_fromSpecResidueField_eq_vanishingIdeal p)
    subst hcenter
    let I := vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)
    let : W.Over S := ⟨U.toBase ≫ g[X]⟩
    let : SmoothOfRelativeDimension 2 g[W] := hU.smoothOfRelativeDimension g[X]
    let : IsIntegral W := hU.isIntegral (g[X])
    let : W.IsProjectiveOver k := U.isProjectiveOver k (h := ⟨rfl⟩)
    intro _ _ hcan
    have hbase : (U.snoc I).toBase ≫ g[X] = I.blowupToBase ≫ g[W] := by
      rw [toBase_snoc, Category.assoc]
      rfl
    have hnodal' : AtWorstNodalOfRelativeDimensionOne (B.subschemeι ≫ I.blowupToBase ≫ g[W]) :=
      hbase ▸ hnodal
    rw [canonicalBundle_snoc k (hU.snoc p hp hI)
      (smoothOfRelativeDimension_blowup_closed_point g[W] hp)] at hcan
    obtain ⟨hD, hcanD, hnodalD, htotal, hnode⟩ :=
      hB.anticanonical_nodal_boundary_point_blowdown k hp hnodal' hcan
    let D := B.map I.blowupToBase
    have hindices' : (U.snoc I).internalBlowupIndices B = ∅ := hindices
    have hE : (I.comap I.blowupToBase).support ≤ B.support := by
      by_contra hn
      have hm := (last_mem_internalBlowupIndices_snoc (T := U) (I := I) (B := B)).mpr hn
      exact Finset.notMem_empty _ (hindices' ▸ hm)
    have hprev : U.internalBlowupIndices D = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ ?_
      have hm := (castSucc_mem_internalBlowupIndices_snoc (I := I) (B := B) j).mpr hj
      exact Finset.notMem_empty _ (hindices' ▸ hm)
    obtain ⟨hU', hD'⟩ := ih hD hnodalD hprev hcanD
    rw [toBase_snoc, map_comp]
    refine ⟨hU'.snoc p hp hI ?_, ?_⟩
    · rw [Category.comp_id, ← isNodeOfReducedBoundary_radical, hD']
      exact hnode.mp hE
    · -- The last exceptional curve already belongs to the reduced boundary.
      rw [comap_comp, ← vanishingIdeal_support, support_comap, ← support_radical (comap _ _),
        hD', ← support_comap, htotal, support_mul, sup_eq_left.mpr hE, vanishingIdeal_support]
      exact B.isReduced_subscheme_iff_radical_eq.mp hnodal.isReduced

/-- If the number of boundary primes increases by the length of a closed-point
tower, every blowup is nodal and the boundary upstairs is the reduced total
transform of its schematic image. -/
theorem IsClosedPointTower.isNodalBoundaryTower_of_ncard_boundaryPrimes_eq_add
    {T : BlowupTower X n Y} (hT : IsClosedPointTower X T)
    {B : Y.IdealSheafData} (hB : B.IsEffectiveCartier)
    (hnodal : AtWorstNodalOfRelativeDimensionOne (B.subschemeι ≫ T.toBase ≫ g[X]))
    (hcard : B.boundaryPrimes.ncard = (B.map T.toBase).boundaryPrimes.ncard + n) :
    let : Y.Over S := ⟨T.toBase ≫ g[X]⟩
    let : SmoothOfRelativeDimension 2 g[Y] := hT.smoothOfRelativeDimension g[X]
    mk hB.toInvertibleSheaf = K(Y) →
    IsNodalBoundaryTower (B.map T.toBase) g[X] (𝟙 X) T ∧
      ((B.map T.toBase).comap T.toBase).radical = B := by
  intro _ _ hcan
  have : Smooth g[X] := SmoothOfRelativeDimension.smooth 2 _
  have : IsNoetherian X := isNoetherian_of_finiteType g[X]
  let : IsReduced B.subscheme := hnodal.isReduced
  have hq := (hT.ncard_boundaryPrimes_add_card_internalBlowupIndices k hB hcan).2
  have hempty : T.internalBlowupIndices B = ∅ := Finset.card_eq_zero.mp (by omega)
  exact hT.isNodalBoundaryTower_of_internalBlowupIndices_eq_empty k hB hnodal hempty hcan

/-- A complexity-zero nodal anticanonical boundary descends along a specified
closed-point tower to a complexity-zero boundary, provided the image has
nonnegative complexity. Every step is a nodal blowup of that image, and the
original boundary is its reduced total transform. -/
theorem IsClosedPointTower.isNodalBoundaryTower_of_hasBoundaryComplexity_zero
    {T : BlowupTower X n Y} (hT : IsClosedPointTower X T)
    {B : Y.IdealSheafData} (hB : B.IsEffectiveCartier)
    (hnodal : AtWorstNodalOfRelativeDimensionOne (B.subschemeι ≫ T.toBase ≫ g[X]))
    (hzero : B.HasBoundaryComplexity 0)
    (hnonneg : ∀ q : ℤ, (B.map T.toBase).HasBoundaryComplexity q → 0 ≤ q) :
    let : Y.Over S := ⟨T.toBase ≫ g[X]⟩
    let : SmoothOfRelativeDimension 2 g[Y] := hT.smoothOfRelativeDimension g[X]
    mk hB.toInvertibleSheaf = K(Y) →
    (B.map T.toBase).HasBoundaryComplexity 0 ∧
      IsNodalBoundaryTower (B.map T.toBase) g[X] (𝟙 X) T ∧
      ((B.map T.toBase).comap T.toBase).radical = B := by
  intro _ _ hcan
  have : Smooth g[X] := SmoothOfRelativeDimension.smooth 2 _
  have : IsNoetherian X := isNoetherian_of_finiteType g[X]
  let : IsReduced B.subscheme := hnodal.isReduced
  have hm := (hT.hasBoundaryComplexity_iff_of_internalBlowupIndices k hB hcan
    (-(T.internalBlowupIndices B).card : ℤ)).mp (by simpa using hzero)
  have := hnonneg _ hm
  have hempty : T.internalBlowupIndices B = ∅ := Finset.card_eq_zero.mp (by omega)
  exact ⟨by simpa [hempty] using hm,
    hT.isNodalBoundaryTower_of_internalBlowupIndices_eq_empty k hB hnodal hempty hcan⟩

end TauCeti.AlgebraicGeometry.BlowupTower

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.SurfacePair.Basic

/-!
# Constructing marked surfaces from a numbered boundary

The closed immersion and Picard marking give a marked pair on the original
schemes, before any choice of rational evaluation.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

namespace QPainleve

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)

variable {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))] [IsIntegral X] [X.IsProjectiveOver K]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (CommRingCat.of K))] (D : X.IdealSheafData)

/-- A closed boundary in its original ambient surface. -/
@[expose, implicit_reducible, simps pair]
def SurfacePair.ofBoundary : SurfacePair K where
  pair := Arrow.mk (Over.homMk (U := Over.mk (D.subscheme ↘ S)) (V := Over.mk (X ↘ S))
    D.subschemeι (D.over_eq_subschemeι_comp.symm))
  closedImmersion := inferInstanceAs (IsClosedImmersion D.subschemeι)
  integral := inferInstanceAs (IsIntegral X)
  smooth := inferInstanceAs (SmoothOfRelativeDimension 2 (X ↘ S))
  projective := inferInstanceAs (X.IsProjectiveOver K)

/-- The defining ideal of the packaged boundary is the original ideal. -/
@[simp]
theorem SurfacePair.ofBoundary_boundaryIdeal :
    (SurfacePair.ofBoundary (K := K) D).boundaryIdeal = D :=
  D.ker_subschemeι

/-- Packaging a Cartier boundary preserves its divisor class. -/
theorem SurfacePair.ofBoundary_boundaryIdeal_class
    (hD' : (SurfacePair.ofBoundary (K := K) D).boundaryIdeal.IsEffectiveCartier)
    (hD : D.IsEffectiveCartier) :
    (LineBundleClass.mk hD'.toInvertibleSheaf)⁻¹ = (LineBundleClass.mk hD.toInvertibleSheaf)⁻¹ :=
  congrArg Inv.inv (LineBundleClass.mk_toInvertibleSheaf_congr _ _
    (SurfacePair.ofBoundary_boundaryIdeal (K := K) D))

/-- Packaging a prestable closed boundary preserves its structure map over the field. -/
instance SurfacePair.prestable_ofBoundary [PrestableFamily (D.subscheme ↘ Spec (.of K))] :
    PrestableFamily ((SurfacePair.ofBoundary (K := K) D).boundary ↘ S) :=
  inferInstanceAs (PrestableFamily (D.subscheme ↘ S))

variable [IsSepClosed K] [PrestableFamily (D.subscheme ↘ Spec (.of K))]
  {n : ℕ} [NeZero n]
  (A : Scheme.NodalCycleNumbering (X := D.subscheme)
    (Empty.elim : Empty → (D.subscheme ↘ Spec (.of K)).smoothLocus) n)

/-- Give the original boundary its specified cycle numbering. -/
@[simps toSurfacePair cycle]
abbrev NumberedSurfacePair.ofBoundary : NumberedSurfacePair K n where
  toSurfacePair := SurfacePair.ofBoundary D
  prestable := inferInstanceAs (PrestableFamily (D.subscheme ↘ S))
  cycle := A

variable {L : Type u} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}
  (μ : B.IsometryEquiv (Chow.intersectionBilinForm K X))

/-- Mark the Picard lattice of a numbered boundary without choosing an evaluation. -/
@[simps toNumberedSurfacePair marking]
abbrev MarkedPair.ofBoundary : MarkedPair K n B :=
  ⟨NumberedSurfacePair.ofBoundary D A, μ⟩

/-- The Picard marking of a packaged boundary is the supplied isometry. -/
@[simp]
theorem MarkedPair.ofBoundary_picardMarking (x : L) :
    (MarkedPair.ofBoundary D A μ).picardMarking x = μ x := by
  rw [MarkedPair.picardMarking_apply]
  rfl

end QPainleve

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.SignedClusterModularGroup.Realization.Surface

/-!
# Constructing marked surfaces from a numbered boundary

The closed immersion and Picard marking give a marked pair on the original
schemes, before any choice of rational evaluation.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

namespace QPainleve.SignedClusterModularGroup

universe u

variable {K : Type u} [Field K] [IsSepClosed K]

local notation "S" => Spec (CommRingCat.of K)

variable {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))] [IsIntegral X] [X.IsProjectiveOver K]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (CommRingCat.of K))] {n : ℕ} [NeZero n]
  {L : Type u} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}

variable (D : X.IdealSheafData)
  [PrestableFamily (D.subscheme ↘ Spec (.of K))]
  (A : Scheme.NodalCycleNumbering (X := D.subscheme)
    (Empty.elim : Empty → (D.subscheme ↘ Spec (.of K)).smoothLocus) n)
  (μ : B.IsometryEquiv (Chow.intersectionBilinForm K X))

/-- Package a numbered closed boundary and a Picard marking on the original surface. -/
-- The underlying surface and boundary must reduce to their given schemes.
@[expose]
def MarkedPair.ofBoundary : MarkedPair K n B where
  pair := Arrow.mk (Over.homMk (U := Over.mk (D.subscheme ↘ S)) (V := Over.mk (X ↘ S))
    D.subschemeι (D.over_eq_subschemeι_comp.symm))
  closedImmersion := inferInstanceAs (IsClosedImmersion D.subschemeι)
  integral := inferInstanceAs (IsIntegral X)
  smooth := inferInstanceAs (SmoothOfRelativeDimension 2 (X ↘ S))
  projective := inferInstanceAs (X.IsProjectiveOver K)
  prestable := inferInstanceAs (PrestableFamily (D.subscheme ↘ S))
  cycle := A
  marking := μ

/-- The Picard marking of a packaged boundary is the supplied isometry. -/
@[simp]
theorem MarkedPair.ofBoundary_picardMarking (x : L) :
    (MarkedPair.ofBoundary D A μ).picardMarking x = μ x := by
  rw [MarkedPair.picardMarking_apply]
  rfl

/-- The defining ideal of the packaged boundary is the original ideal. -/
@[simp]
theorem MarkedPair.ofBoundary_ker :
    (MarkedPair.ofBoundary D A μ).pair.hom.left.ker = D :=
  D.ker_subschemeι

/-- The line bundle of the packaged boundary has the class of the original Cartier divisor. -/
theorem MarkedPair.ofBoundary_boundaryIdeal_class
    (hD' : (MarkedPair.ofBoundary D A μ).pair.hom.left.ker.IsEffectiveCartier)
    (hD : D.IsEffectiveCartier) :
    (LineBundleClass.mk hD'.toInvertibleSheaf)⁻¹ = (LineBundleClass.mk hD.toInvertibleSheaf)⁻¹ :=
  congrArg Inv.inv (LineBundleClass.mk_toInvertibleSheaf_congr _ _
    (MarkedPair.ofBoundary_ker D A μ))

/-- The packaged cycle retains the specified numbering on the closed boundary. -/
@[simp]
theorem MarkedPair.ofBoundary_cycle :
    (MarkedPair.ofBoundary D A μ).cycle = A :=
  (rfl)

end QPainleve.SignedClusterModularGroup

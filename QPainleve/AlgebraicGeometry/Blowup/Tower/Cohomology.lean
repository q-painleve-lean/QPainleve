/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Point
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
import QPainleve.AlgebraicGeometry.Modules.Pushforward.Higher.Composition

/-!
# Cohomology along towers of point blowups

The cohomology of a finite locally free sheaf on a smooth surface agrees in each degree
with that of its pullback along an ordered tower of closed point blowups. Two such
towers to a common surface compare the structure-sheaf cohomology of their bases.
Positive higher direct images of the structure sheaf vanish for regular point towers
over locally Noetherian schemes.
The cohomology comparison iterates `Scheme.IdealSheafData.pointBlowupCohomologyLinearEquiv`.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsClosedPointTower

open QPainleve

variable {X Y W : Scheme.{u}} {m n : ℕ}
variable (k : Type u) [Field k]
  [X.Over (Spec (.of k))]

variable [Y.Over (Spec (.of k))]

/-- Vanishing of second cohomology after pullback along a closed-point blowup tower and
an isomorphism implies vanishing on the base surface. -/
theorem subsingleton_cohomology_two_of_pullback_tower_iso
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
    {T : BlowupTower X n Y} (hT : IsClosedPointTower X T)
    [T.toBase.IsOver (Spec (.of k))] {W : Scheme.{u}} [W.Over (Spec (.of k))]
    (e : W ≅ Y) [e.hom.IsOver (Spec (.of k))] (L : InvertibleSheaf X)
    (h : Subsingleton (Cohomology
      ((InvertibleSheaf.pullback e.hom).obj ((InvertibleSheaf.pullback T.toBase).obj L)).obj 2)) :
    Subsingleton (Cohomology L.obj 2) := by
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  obtain ⟨eT⟩ := (hT.isRegularPointTower
    (X ↘ Spec (.of k))).nonempty_cohomologyLinearEquiv_pullback k
      ((InvertibleSheaf.toFiniteLocallyFree X).obj L) 2
  let M := (InvertibleSheaf.pullback T.toBase).obj L
  have eLM : Cohomology L.obj 2 ≃ₗ[k] Cohomology M.obj 2 := by
    rw [InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj] at eT
    exact eT
  have eMN : Cohomology M.obj 2 ≃ₗ[k]
      Cohomology ((InvertibleSheaf.pullback e.hom).obj M).obj 2 := by
    rw [InvertibleSheaf.pullback_obj_obj]
    exact (e.hom.cohomologyPullbackBaseLinearEquivOfIsIso k M.obj 2).symm
  exact (eLM.trans eMN).injective.subsingleton

variable [W.Over (Spec (.of k))]
  {T : BlowupTower X m W} {U : BlowupTower Y n W}
  [T.toBase.IsOver (Spec (.of k))] [U.toBase.IsOver (Spec (.of k))]

/-- A common resolution by closed point blowups identifies the structure-sheaf
cohomology of the two smooth surfaces in every degree. -/
theorem nonempty_cohomologyTrivialLinearEquiv_of_common_resolution
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k))]
    (hT : IsClosedPointTower X T) (hU : IsClosedPointTower Y U) (i : ℕ) :
    Nonempty (Cohomology (InvertibleSheaf.trivial X).obj i ≃ₗ[k]
      Cohomology (InvertibleSheaf.trivial Y).obj i) := by
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
  have := SmoothOfRelativeDimension.smooth 2 (Y ↘ Spec (.of k))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  obtain ⟨eT⟩ := (hT.isRegularPointTower
    (X ↘ Spec (.of k))).nonempty_cohomologyLinearEquiv_trivial k i
  obtain ⟨eU⟩ := (hU.isRegularPointTower
    (Y ↘ Spec (.of k))).nonempty_cohomologyLinearEquiv_trivial k i
  exact ⟨eT.trans eU.symm⟩

/-- For a common resolution by closed point blowups, the structure sheaves of the two
smooth surfaces have equal Euler characteristics at every cutoff. -/
theorem eulerCharBelow_trivial_eq_of_common_resolution
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k))]
    (hT : IsClosedPointTower X T) (hU : IsClosedPointTower Y U) (q : ℕ) :
    LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) q =
      LineBundleClass.eulerCharBelow k (1 : LineBundleClass Y) q := by
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
  have := SmoothOfRelativeDimension.smooth 2 (Y ↘ Spec (.of k))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  have h := (hT.isRegularPointTower (X ↘ Spec (.of k))).eulerCharBelow_pullback_toBase k 1 q
  have h' := (hU.isRegularPointTower (Y ↘ Spec (.of k))).eulerCharBelow_pullback_toBase k 1 q
  rw [LineBundleClass.pullback_one] at h h'
  exact h.symm.trans h'

end TauCeti.AlgebraicGeometry.BlowupTower.IsClosedPointTower

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower

open AlgebraicGeometry.Scheme.IdealSheafData CategoryTheory.Limits CategoryTheory.MonoidalCategory

variable {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y}

/-- All positive higher direct images of the structure sheaf vanish along a tower
of blowups of regular closed points of local dimension two. -/
theorem isZero_higherDirectImage_toBase [IsLocallyNoetherian X]
    (hT : IsRegularPointTower X T) (q : ℕ) :
    IsZero ((T.toBase.higherDirectImage (q + 1)).obj (𝟙_ Y.Modules)) := by
  induction hT with
  | nil =>
    rw [toBase_nil]
    exact Scheme.Hom.isZero_higherDirectImage_succ_of_isAffineHom (𝟙 X) _ q
  | @snoc n Y T _ p hp _ hdim ih =>
    have := T.isLocallyNoetherian
    rw [toBase_snoc, Scheme.Hom.isZero_higherDirectImage_comp_unit_iff _
      T.toBase (isIso_app_blowupToBase_vanishingIdeal_closure_singleton hp hdim)
      (isZero_higherDirectImage_blowupToBase_vanishingIdeal_closure_singleton hp hdim)]
    exact ih

end TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower

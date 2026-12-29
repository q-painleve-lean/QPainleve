/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Exceptional.Transform
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Regular
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Subtraction

/-! # Persistence and separation at a boundary blowup -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry LineBundleClass Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

open QPainleve

variable {D X Y : Scheme.{u}} {i : D ⟶ X} {n : ℕ}

variable {T : WithBoundary i n Y} [IsIntegral Y] [IsNoetherian Y]
    {p : D} [IsRegularLocalRing (Y.presheaf.stalk (T.boundaryι p))]
    (hp : IsClosed ({p} : Set D))
    (hpC : (D.fromSpecResidueField p).ker.IsEffectiveCartier)
    (hd : ringKrullDim (Y.presheaf.stalk (T.boundaryι p)) = 2)
    {A : LineBundleClass Y}

include hp hd

/-- Blowing up away from the boundary cut preserves it and pulls back the class. -/
theorem HasBoundaryCurve.snoc_of_notMem {K : D.IdealSheafData}
    (h : HasBoundaryCurve T.boundaryι K A) (hn : p ∉ (K.support : Set D)) :
    let J := (D.fromSpecResidueField p).ker
    let I := J.map T.boundaryι
    HasBoundaryCurve (T.snoc J hpC).boundaryι K (pullback I.blowupToBase A) := by
  obtain ⟨C, hC, hreg, hint, hdim, hr, hc⟩ := hasBoundaryCurve_iff.mp h
  obtain ⟨C', hC', hreg', hint', hdim', hr', hc'⟩ :=
    T.exists_strictTransform_curve hp hpC hd hC hdim
  have hord : C.stalkOrder (T.boundaryι p) = 0 := by
    apply (C.stalkOrder_eq_zero_iff _).mpr
    rwa [← hr, support_comap, Closeds.coe_preimage, Set.mem_preimage] at hn
  apply hasBoundaryCurve_iff.mpr
  exact ⟨C', hC', hreg', hint', hdim', by simpa [hord, hr] using hr',
    by simpa [hord, hc] using hc'⟩

/-- A second blowup at the single reduced point of intersection with the
boundary separates the strict transform from the boundary. -/
theorem HasBoundaryCurve.snoc_self
    (h : HasBoundaryCurve T.boundaryι (D.fromSpecResidueField p).ker A) :
    let J := (D.fromSpecResidueField p).ker
    let I := J.map T.boundaryι
    HasBoundaryCurve (T.snoc J hpC).boundaryι ⊤
      (pullback I.blowupToBase A / I.blowupExceptionalClass) := by
  obtain ⟨C, hC, hreg, hint, hdim, hr, hc⟩ := hasBoundaryCurve_iff.mp h
  obtain ⟨C', hC', hreg', hint', hdim', hr', hc'⟩ :=
    T.exists_strictTransform_curve hp hpC hd hC hdim
  have hord : C.stalkOrder (T.boundaryι p) = 1 := by
    apply hC.stalkOrder_eq_one_of_isRegular
    have hmem : p ∈ ((C.comap T.boundaryι).support : Set D) := by
      simp [hr, Scheme.support_ker_fromSpecResidueField_of_isClosed hp]
    rw [support_comap] at hmem
    exact hmem
  apply hasBoundaryCurve_iff.mpr
  refine ⟨C', hC', hreg', hint', hdim', ?_, by simpa [hord, hc, div_eq_mul_inv] using hc'⟩
  apply hpC.mul_left_cancel
  simpa [hord, hr, mul_comm] using hr'

end TauCeti.AlgebraicGeometry.BlowupTower

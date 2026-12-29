/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Exceptional.Order
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Sheaf
public import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.ResidueField

/-! # Derived restriction of the exceptional block to the boundary

On any blowup tower, the sheaves attached to previous stages pull back
to the corresponding total normal lines. For blowups along a fixed boundary
their derived restrictions to the final boundary are the normal lines of
the original centres, even when those centres repeat. At a reduced point
this gives a residue-field skyscraper, up to isomorphism.
-/

public noncomputable section

open DerivedCategory

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData LineBundleClass

universe u v w

namespace TauCeti.AlgebraicGeometry.BlowupTower

variable {X : Scheme.{u}} {n : ℕ}

variable {D : Scheme.{u}} (i : D ⟶ X) [IsClosedImmersion i]
    (J : Fin n → {I : D.IdealSheafData // I.IsEffectiveCartier})

local notation "A" => alongBoundary i J

variable [HasDerivedCategory.{v} D.Modules] [HasDerivedCategory.{w} (alongBoundary i J).1.Modules]

/-- On the boundary the derived pullback is the normal line of the prescribed centre. -/
def derivedPullbackExceptionalSheafBoundaryIso (j : Fin n) (d : ℤ) :
    (A).2.boundaryι.derivedPullback.obj
        ((singleFunctor _ d).obj ((A).2.toTower.exceptionalSheaf j)) ≅
      (singleFunctor _ d).obj (J j).property.normalPushforward :=
  eqToIso (congrArg (fun M ↦ (A).2.boundaryι.derivedPullback.obj ((singleFunctor _ d).obj M))
    ((A).2.toTower.exceptionalSheaf_def j)) ≪≫
    derivedPullbackNormalIsoOfEq (A).2.boundaryι
      ((A).2.toTower.totalExceptional j).property d (J j).property
      (comap_totalExceptional_alongBoundary i J j)

theorem derivedPullbackExceptionalSheafBoundaryIso_eq (j : Fin n) (d : ℤ) :
    derivedPullbackExceptionalSheafBoundaryIso i J j d =
      eqToIso (congrArg (fun M ↦ (A).2.boundaryι.derivedPullback.obj ((singleFunctor _ d).obj M))
        ((A).2.toTower.exceptionalSheaf_def j)) ≪≫
        derivedPullbackNormalIsoOfEq (A).2.boundaryι
          ((A).2.toTower.totalExceptional j).property d (J j).property
          (comap_totalExceptional_alongBoundary i J j) := (rfl)

/-- Each reduced point centre gives its skyscraper in the same degree, even
after further blowups at that centre. -/
theorem nonempty_iso_derivedPullbackExceptionalSheaf_skyscraperResidueField
    (j : Fin n) [Subsingleton (J j).val.subscheme] [IsReduced (J j).val.subscheme]
    (p : (J j).val.subscheme) (d : ℤ) :
    Nonempty ((A).2.boundaryι.derivedPullback.obj
        ((singleFunctor _ d).obj ((A).2.toTower.exceptionalSheaf j)) ≅
      (singleFunctor _ d).obj (D.skyscraperResidueField ((J j).val.subschemeι p))) := by
  obtain ⟨e⟩ := (J j).val.nonempty_iso_tensor_pushforwardSubscheme_skyscraperResidueField
    (J j).property.toInvertibleSheaf.dual p
  refine ⟨derivedPullbackExceptionalSheafBoundaryIso i J j d ≪≫ (singleFunctor _ d).mapIso ?_⟩
  rw [(J j).property.normalPushforward_def]
  exact e

end TauCeti.AlgebraicGeometry.BlowupTower

/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.VectorBundle
public import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
public import TauCeti.AlgebraicGeometry.Blowup.Cohomology

/-! # Derived pullback recovery on a point blowup -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

open DerivedCategory

universe u v w

open CategoryTheory.MonoidalCategory

open AlgebraicGeometry.Scheme.IdealSheafData

namespace QPainleve

variable {X : Scheme.{u}} {p : X}

local notation "Iₚ" => Scheme.Hom.ker (Scheme.fromSpecResidueField X p)
local notation "Y" => blowup Iₚ
local notation "π" => blowupToBase Iₚ
variable [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} (X.fromSpecResidueField p).ker.blowup.Modules]

local notation "Rπ" => (Scheme.Hom.totalDirectImage π)
local notation "S" => (singleFunctor (Scheme.Modules Y) 0)

local notation "P" => (Scheme.Modules.pullback π)

variable [IsLocallyNoetherian X] (hp : IsClosed ({p} : Set X))
    [IsRegularLocalRing (X.presheaf.stalk p)]
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2)

/-- The derived direct image of the pullback of a vector bundle along a
regular point blowup recovers the original bundle in degree zero. -/
def pointBlowupTotalDirectImagePullbackIso (V : FiniteLocallyFreeSheaf X) :
    (singleFunctor X.Modules 0).obj V.obj ≅ (Rπ).obj ((S).obj ((P).obj V.obj)) := by
  refine (π).totalDirectImagePullbackIsoOfIsIsoApp ?_ ?_ V
  · rw [X.ker_fromSpecResidueField_eq_vanishingIdeal]
    exact isIso_app_blowupToBase_vanishingIdeal_closure_singleton hp hdim
  · rw [X.ker_fromSpecResidueField_eq_vanishingIdeal]
    exact isZero_higherDirectImage_blowupToBase_vanishingIdeal_closure_singleton hp hdim

/-- The comparison is induced by the pullback unit followed by the derived unit. -/
@[reassoc, simp]
theorem pointBlowupTotalDirectImagePullbackIso_hom (V : FiniteLocallyFreeSheaf X) :
    (pointBlowupTotalDirectImagePullbackIso hp hdim V).hom =
      (singleFunctor X.Modules 0).map ((pullbackPushforwardAdjunction π).unit.app V.obj) ≫
        ((pushforward π).rightDerivedFunctorSingleUnit 0).app ((P).obj V.obj) := by
  unfold pointBlowupTotalDirectImagePullbackIso
  exact (π).totalDirectImagePullbackIsoOfIsIsoApp_hom _ _ V

/-- The pullback comparison on a point blowup respects all bundle maps. -/
@[reassoc]
theorem pointBlowupTotalDirectImagePullbackIso_naturality
    {V W : FiniteLocallyFreeSheaf X} (φ : V.obj ⟶ W.obj) :
    (singleFunctor X.Modules 0).map φ ≫ (pointBlowupTotalDirectImagePullbackIso hp hdim W).hom =
      (pointBlowupTotalDirectImagePullbackIso hp hdim V).hom ≫ (Rπ).map ((S).map ((P).map φ)) := by
  unfold pointBlowupTotalDirectImagePullbackIso
  exact (π).totalDirectImagePullbackIsoOfIsIsoApp_naturality _ _ φ

end QPainleve

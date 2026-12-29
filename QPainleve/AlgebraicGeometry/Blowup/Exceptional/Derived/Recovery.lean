/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Exceptional.Derived.PositiveTwist
public import TauCeti.AlgebraicGeometry.Blowup.Cohomology

/-! # Recovery after one positive exceptional twist -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

open DerivedCategory

universe u v w

open CategoryTheory.MonoidalCategory

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {p : X}

local notation "Iₚ" => Scheme.Hom.ker (Scheme.fromSpecResidueField X p)
local notation "Y" => blowup Iₚ
local notation "π" => blowupToBase Iₚ
variable [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} (X.fromSpecResidueField p).ker.blowup.Modules]

local notation "Rπ" => (Scheme.Hom.totalDirectImage π)
local notation "S" => (singleFunctor (Scheme.Modules Y) 0)

local notation "hE" => (Scheme.IdealSheafData.isEffectiveCartier_comap_blowupToBase Iₚ)
local notation "P" => (Scheme.Modules.pullback π)

variable [IsLocallyNoetherian X] (hp : IsClosed ({p} : Set X))
    [IsRegularLocalRing (X.presheaf.stalk p)]
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2)

/-- The derived direct image of the pullback of a vector bundle along a
regular point blowup recovers the original bundle in degree zero. -/
def pointBlowupTotalDirectImagePullbackIso (V : FiniteLocallyFreeSheaf X) :
    (singleFunctor X.Modules 0).obj V.obj ≅ (Rπ).obj ((S).obj ((P).obj V.obj)) := by
  refine (π).totalDirectImagePullbackIsoOfIsIsoApp ?_ ?_ V
  · rw [ker_fromSpecResidueField_eq_vanishingIdeal]
    exact isIso_app_blowupToBase_vanishingIdeal_closure_singleton hp hdim
  · rw [ker_fromSpecResidueField_eq_vanishingIdeal]
    exact isZero_higherDirectImage_blowupToBase_vanishingIdeal_closure_singleton hp hdim

/-- Identify the comparison with the general pullback comparison for
any proofs of the structure-sheaf direct image properties. -/
theorem pointBlowupTotalDirectImagePullbackIso_eq
    (hf : ∀ U, IsIso ((π).app U))
    (h : ∀ q : ℕ, IsZero (((π).higherDirectImage (q + 1)).obj (𝟙_ (Y).Modules)))
    (V : FiniteLocallyFreeSheaf X) :
    pointBlowupTotalDirectImagePullbackIso hp hdim V =
      (π).totalDirectImagePullbackIsoOfIsIsoApp hf h V := by rfl

/-- Adding the exceptional divisor once to a pulled-back vector bundle
preserves the comparison with the original vector bundle. -/
def pointBlowupTotalDirectImagePositiveTwistIso (V : FiniteLocallyFreeSheaf X) :
    (singleFunctor X.Modules 0).obj V.obj ≅
      (Rπ).obj ((S).obj ((P).obj V.obj ⊗ (hE).toInvertibleSheaf.dual.obj)) :=
  have := isIso_totalDirectImage_map_toPositiveTwist_pointBlowup hp hdim V
  pointBlowupTotalDirectImagePullbackIso hp hdim V ≪≫
    asIso ((Rπ).map ((S).map ((hE).toPositiveTwist ((P).obj V.obj))))

@[reassoc, simp]
theorem pointBlowupTotalDirectImagePositiveTwistIso_hom (V : FiniteLocallyFreeSheaf X) :
    (pointBlowupTotalDirectImagePositiveTwistIso hp hdim V).hom =
      (pointBlowupTotalDirectImagePullbackIso hp hdim V).hom ≫
        (Rπ).map ((S).map ((hE).toPositiveTwist ((P).obj V.obj))) := by rfl

/-- For the blowup of a regular closed surface point, `Rπ_*𝒪(E) ≅ 𝒪`
with no rationality assumption on the center. -/
def pointBlowupTotalDirectImageExceptionalIso :
    (Rπ).obj ((S).obj (hE).toInvertibleSheaf.dual.obj) ≅
      (singleFunctor X.Modules 0).obj (𝟙_ X.Modules) :=
  let L := (hE).toInvertibleSheaf.dual.obj
  let e := (tensorRight L).mapIso (pullbackObjUnitIso π) ≪≫ λ_ L
  ((Rπ).mapIso ((S).mapIso e)).symm ≪≫
    (pointBlowupTotalDirectImagePositiveTwistIso hp hdim (𝟙_ (FiniteLocallyFreeSheaf X))).symm

@[reassoc, simp]
theorem pointBlowupTotalDirectImageExceptionalIso_inv :
    (pointBlowupTotalDirectImageExceptionalIso hp hdim).inv =
      (pointBlowupTotalDirectImagePositiveTwistIso hp hdim (𝟙_ (FiniteLocallyFreeSheaf X))).hom ≫
        (Rπ).map ((S).map ((pullbackObjUnitIso π).hom ▷ (hE).toInvertibleSheaf.dual.obj ≫
          (λ_ (hE).toInvertibleSheaf.dual.obj).hom)) := by rfl

end AlgebraicGeometry.Scheme.IdealSheafData

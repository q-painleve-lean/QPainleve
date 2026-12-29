/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Exceptional.Derived.PositiveTwist
public import QPainleve.AlgebraicGeometry.Blowup.Point.Derived

/-! # Recovery after one positive exceptional twist -/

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

local notation "hE" => (Scheme.IdealSheafData.isEffectiveCartier_comap_blowupToBase Iₚ)
local notation "P" => (Scheme.Modules.pullback π)

variable [IsLocallyNoetherian X] (hp : IsClosed ({p} : Set X))
    [IsRegularLocalRing (X.presheaf.stalk p)]
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2)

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

/-- Recovery through the positive twist is natural in the bundle. -/
@[reassoc]
theorem pointBlowupTotalDirectImagePositiveTwistIso_naturality
    {V W : FiniteLocallyFreeSheaf X} (φ : V.obj ⟶ W.obj) :
    (singleFunctor X.Modules 0).map φ ≫
        (pointBlowupTotalDirectImagePositiveTwistIso hp hdim W).hom =
      (pointBlowupTotalDirectImagePositiveTwistIso hp hdim V).hom ≫
        (Rπ).map ((S).map ((P).map φ ▷ (hE).toInvertibleSheaf.dual.obj)) := by
  rw [pointBlowupTotalDirectImagePositiveTwistIso_hom,
    pointBlowupTotalDirectImagePositiveTwistIso_hom,
    pointBlowupTotalDirectImagePullbackIso_naturality_assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, IsEffectiveCartier.toPositiveTwist_naturality,
    Functor.map_comp, Functor.map_comp]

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

end QPainleve

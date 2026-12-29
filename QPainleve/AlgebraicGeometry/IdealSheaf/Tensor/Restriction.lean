/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.CartierPairing
public import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.MayerVietoris

import QPainleve.AlgebraicGeometry.Modules.Pullback.Adjunction

/-! # Restriction to nested closed subschemes on global sections -/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}}

variable {I J : X.IdealSheafData} (h : I ≤ J) (M : X.Modules)

local notation "F" => inclusion h
local notation "e" => inclusion_subschemeι h

private theorem tensorRestriction_unit :
    (M ◁ pushforwardSubschemeMap h) ≫ J.tensorPushforwardSubschemeHom M ≫
      (pushforward J.subschemeι).map
        ((pullbackCongr e).inv.app M ≫ (pullbackComp F I.subschemeι).inv.app M) ≫
      (pushforwardCongr e).inv.app _ =
    I.tensorPushforwardSubschemeHom M ≫
      (pushforward I.subschemeι).map
        ((pullbackPushforwardAdjunction F).unit.app ((pullback I.subschemeι).obj M)) ≫
      (pushforwardComp F I.subschemeι).hom.app _ := by
  have : Epi (M ◁ I.toPushforwardSubscheme) := by infer_instance
  rw [← cancel_epi ((ρ_ M).inv ≫ M ◁ I.toPushforwardSubscheme)]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    toPushforwardSubscheme_pushforwardSubschemeMap, tensorPushforwardSubschemeHom_unit_assoc]
  exact unit_comp_pushforward_map_pullbackComp_inv_app_of_eq F I.subschemeι e M

variable (k : Type u) [CommRing k] [X.Over (Spec (.of k))]

/-- The section of the pullback represented by a degree-zero tensor class. -/
def tensorRestrictionSection (I : X.IdealSheafData)
    (x : Cohomology (M ⊗ I.pushforwardSubscheme) 0) :
    Γ((pullback I.subschemeι).obj M, ⊤) :=
  (I.tensorPushforwardSubschemeHom M).app ⊤ (cohomologyZeroEquiv _ x)

theorem tensorRestrictionSection_def (I : X.IdealSheafData)
    (x : Cohomology (M ⊗ I.pushforwardSubscheme) 0) :
    tensorRestrictionSection M I x =
      (I.tensorPushforwardSubschemeHom M).app ⊤ (cohomologyZeroEquiv _ x) := (rfl)

@[simp]
theorem tensorRestrictionSection_add (I : X.IdealSheafData)
    (x y : Cohomology (M ⊗ I.pushforwardSubscheme) 0) :
    tensorRestrictionSection M I (x + y) =
      tensorRestrictionSection M I x + tensorRestrictionSection M I y := by
  simp only [tensorRestrictionSection_def, map_add]
  rfl

@[simp]
theorem tensorRestrictionSection_zero (I : X.IdealSheafData) :
    tensorRestrictionSection M I 0 = 0 := by
  rw [tensorRestrictionSection_def, map_zero, map_zero]
  rfl

/-- Tensor restriction on degree-zero classes pulls sections back along the inclusion. -/
theorem tensorRestrictionSection_map (x : Cohomology (M ⊗ I.pushforwardSubscheme) 0) :
    (((pullbackCongr e).inv.app M ≫ (pullbackComp F I.subschemeι).inv.app M).app ⊤)
      (tensorRestrictionSection M J (tensorRestrictionMap k M h x)) =
    (F).pullbackSectionsLE ((pullback I.subschemeι).obj M) ⊤ ⊤ (by simp)
      (tensorRestrictionSection M I x) := by
  have eq := congrArg (fun φ ↦ φ.app ⊤ (cohomologyZeroEquiv _ x)) (tensorRestriction_unit h M)
  simp only [Modules.Hom.comp_app, ConcreteCategory.comp_apply, pushforward_map_app,
    pushforwardComp_hom_app_app, pushforwardCongr_inv_app_app] at eq
  have hx := cohomologyZeroBaseLinearEquiv_naturality k X (M ◁ pushforwardSubschemeMap h) x
  rw [cohomologyZeroBaseLinearEquiv_apply, cohomologyZeroBaseLinearEquiv_apply] at hx
  rw [tensorRestrictionSection_def, tensorRestrictionMap_def, Scheme.Hom.pullbackSectionsLE_top,
    Scheme.Hom.pullbackSections_apply]
  erw [hx]
  erw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id] at eq
  rw [Modules.Hom.comp_app]
  exact eq

/-- For a vector bundle the section comparison is bijective, so it transports both
injectivity and surjectivity of restriction. -/
theorem bijective_tensorRestrictionSection (I : X.IdealSheafData)
    (E : FiniteLocallyFreeSheaf X) : Function.Bijective (tensorRestrictionSection E.obj I) := by
  have := I.isIso_tensorPushforwardSubschemeHom E
  exact (ConcreteCategory.bijective_of_isIso
    ((I.tensorPushforwardSubschemeHom E.obj).app ⊤)).comp (cohomologyZeroEquiv _).bijective

/-- A vector bundle has surjective tensor restriction exactly when every section on the
smaller subscheme lifts along the inclusion. -/
theorem surjective_tensorRestrictionMap_iff_pullbackSectionsLE
    (E : FiniteLocallyFreeSheaf X) :
    Function.Surjective (tensorRestrictionMap k E.obj h) ↔
      Function.Surjective ((inclusion h).pullbackSectionsLE ((pullback I.subschemeι).obj E.obj)
        ⊤ ⊤ (by simp)) := by
  let c := (pullbackCongr (inclusion_subschemeι h)).inv.app E.obj ≫
    (pullbackComp (inclusion h) I.subschemeι).inv.app E.obj
  have hc := (ConcreteCategory.bijective_of_isIso (c.app ⊤)).comp
    (bijective_tensorRestrictionSection J E)
  rw [← Function.Surjective.of_comp_iff' hc, ← Function.Surjective.of_comp_iff _
    (bijective_tensorRestrictionSection I E).surjective]
  exact iff_of_eq <| congrArg Function.Surjective
    (funext (tensorRestrictionSection_map h E.obj k))

end AlgebraicGeometry.Scheme.IdealSheafData

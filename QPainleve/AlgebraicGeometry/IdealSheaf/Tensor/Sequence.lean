/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence

/-! # Compatibility of the tensor-to-pushforward map with nested closed immersions -/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}}

variable {I J : X.IdealSheafData} (h : I ≤ J) (M : X.Modules)

local notation "F" => inclusion h
local notation "e" => inclusion_subschemeι h

/-- The canonical tensor-to-pushforward maps for nested closed subschemes
intertwine restriction with the unit of pullback along the inclusion. -/
@[reassoc]
theorem tensorRestriction_unit :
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
  generalize_proofs he
  generalize J.subschemeι = i at he ⊢
  subst i
  simpa using unit_comp_pushforward_map_pullbackComp_inv_app F I.subschemeι M

end AlgebraicGeometry.Scheme.IdealSheafData

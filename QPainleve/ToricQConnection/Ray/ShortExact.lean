/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Ray.Localization
public import QPainleve.ToricQConnection.Ray.Quotient

/-! # The short exact sequence of a saturated torus submodule -/

public noncomputable section

open LinearMap

namespace QPainleve.ToricQConnection.LocalizedRay

variable {K R W : Type*} [Field K] [CommSemiring R] [Algebra K R]
    [AddCommGroup W] [Module K W] (D : LocalizedRay K R W)
    (L : letI := D.torusModule; Submodule R W)
    (hL : letI := D.torusModule; ∀ y, D.parameter • y ∈ L → y ∈ L)

local notation "S" => (@Submodule.restrictScalars K R W _ _ _ _ D.torusModule _ D.torusTower L)
local notation "P" => D.intersection S 0
local notation "A" => D.restrict L hL
local notation "B" => D.quotient L hL

/-- At the base vertex the subray is the inverse image of the torus submodule,
and the quotient ray is the quotient by that same inverse image. Both maps
intertwine the circuits since these act by the normal parameter. -/
def restrictQuotientShortExact : BaseShortExact A D B where
  incl := (P).subtype
  proj := (P).mkQ
  injective := (P).injective_subtype
  exact := LinearMap.exact_subtype_mkQ P
  surjective := (P).mkQ_surjective
  incl_comm := by
    rw [circuitMap_eq_lsmul, circuitMap_eq_lsmul]
    rfl
  proj_comm := by
    rw [circuitMap_eq_lsmul, circuitMap_eq_lsmul]
    rfl

local notation "E" => D.restrictQuotientShortExact L hL

@[simp] theorem restrictQuotientShortExact_incl :
    (E).incl = (P).subtype := by rfl

@[simp] theorem restrictQuotientShortExact_proj :
    (E).proj = (P).mkQ := by rfl

/-- The localization of the base inclusion is the torus submodule inclusion. -/
@[simp↓] theorem mapTorus_restrictQuotientShortExact_incl :
    mapTorus A D (E).incl (E).incl_comm = (S).subtype := by
  symm
  apply mapTorus_unique
  · apply LinearMap.ext
    intro x
    rw [comp_apply, comp_apply, torusParameter_apply, torusParameter_apply]
    rfl
  · exact LinearMap.ext fun x ↦ D.coe_toTorus_restrict L hL x

/-- The localization of the base projection is the torus quotient map. -/
@[simp↓] theorem mapTorus_restrictQuotientShortExact_proj :
    mapTorus D B (E).proj (E).proj_comm = (S).mkQ := by
  symm
  apply mapTorus_unique
  · apply LinearMap.ext
    intro x
    rw [comp_apply, comp_apply, torusParameter_apply, torusParameter_apply]
    rfl
  · exact LinearMap.ext fun x ↦ (D.toTorus_quotient_mk L hL x).symm

end QPainleve.ToricQConnection.LocalizedRay

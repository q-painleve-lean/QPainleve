/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.BaseChange.FunctionField
public import QPainleve.Geometry.Toric.Fan.FunctionField

import QPainleve.AlgebraicGeometry.Scheme.FunctionField
import QPainleve.Geometry.Toric.BaseChange.Subfan

/-!
# Function fields under subdivision

A subdivision induces the identity on the common dense torus. Its morphism of toric
schemes is therefore dominant and its pullback on function fields is an isomorphism.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.Toric.Fan.IsSubdivision

universe u

variable {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i} (h : Φ.IsSubdivision Ψ)

variable [Nonempty Φ.cones] [Nonempty Ψ.cones]

/-- A subdivision of nonempty fans induces a dominant morphism of toric schemes. -/
instance isDominant_algebraicMap : IsDominant h.toFanHom.algebraicMap := by
  let j := Φ.denseTorusι inferInstance
  have : IsDominant (j ≫ h.toFanHom.algebraicMap) := by
    rw [h.denseTorusι_comp_algebraicMap inferInstance inferInstance]
    infer_instance
  exact IsDominant.of_comp j _

/-- A subdivision of nonempty fans induces an isomorphism on function fields. -/
instance isIso_functionFieldMap : IsIso h.toFanHom.algebraicMap.functionFieldMap := by
  let j := Φ.denseTorusι inferInstance
  apply IsIso.of_isIso_fac_right (f := j.functionFieldMap)
    (h := (Ψ.denseTorusι inferInstance).functionFieldMap)
  rw [← Scheme.Hom.functionFieldMap_comp]
  exact Scheme.Hom.functionFieldMap_congr (h.denseTorusι_comp_algebraicMap _ _)

end TauCeti.Toric.Fan.IsSubdivision

namespace TauCeti.Toric.Fan.IsSubdivision

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i} (h : Φ.IsSubdivision Ψ)
  [hΦ : Nonempty Φ.cones] [hΨ : Nonempty Ψ.cones]

local notation "hbotΦ" => Fan.bot_mem Φ (Subtype.property (Nonempty.some hΦ))
local notation "hbotΨ" => Fan.bot_mem Ψ (Subtype.property (Nonempty.some hΨ))

/-- A subdivision of nonempty fans induces a dominant morphism of fan schemes. -/
instance isDominant_finiteFanSchemeHom : IsDominant (h.toFanHom.finiteFanSchemeHom R) := by
  let j := Φ.affineChartι R ⟨⊥, hbotΦ⟩
  have : IsDominant (j ≫ h.toFanHom.finiteFanSchemeHom R) := by
    rw [h.affineChartι_comp_finiteFanSchemeHom R hbotΦ hbotΨ]
    infer_instance
  exact IsDominant.of_comp j _

/-- A subdivision of nonempty fans over a domain induces an isomorphism on function fields. -/
instance isIso_functionFieldMap_finiteFanSchemeHom [IsDomain R] :
    IsIso (h.toFanHom.finiteFanSchemeHom R).functionFieldMap := by
  let j := Φ.affineChartι R ⟨⊥, hbotΦ⟩
  apply IsIso.of_isIso_fac_right (f := j.functionFieldMap)
    (h := (Ψ.affineChartι R ⟨⊥, hbotΨ⟩).functionFieldMap)
  rw [← Scheme.Hom.functionFieldMap_comp]
  exact Scheme.Hom.functionFieldMap_congr (h.affineChartι_comp_finiteFanSchemeHom R _ _)

end TauCeti.Toric.Fan.IsSubdivision

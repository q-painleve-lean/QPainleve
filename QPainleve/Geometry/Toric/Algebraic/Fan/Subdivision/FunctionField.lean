/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.BaseChange.FunctionField
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision.Basic

import QPainleve.Geometry.Toric.Algebraic.BaseChange.Subfan

import QPainleve.AlgebraicGeometry.Scheme.FunctionField

/-!
# Function fields under subdivision

A subdivision induces the identity on the common dense torus. Its morphism of toric
schemes is therefore dominant and its pullback on function fields is an isomorphism.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.Toric.Fan.IsSubdivision

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i} (h : Φ.IsSubdivision Ψ)

variable [hΦ : Nonempty Φ.cones]

/-- A subdivision of nonempty fans induces a dominant morphism of toric schemes. -/
instance isDominant_finiteFanSchemeHom : IsDominant (h.toFanHom.finiteFanSchemeHom R) := by
  apply h.toFanHom.isDominant_finiteFanSchemeHom_of_injective_dualMap R hΦ
  intro a b hab
  simpa only [h.toFanHom_latticeMap, AddMonoidHom.comp_id] using hab

variable [IsDomain R]

/-- A subdivision of nonempty fans induces an isomorphism on function fields. -/
instance isIso_functionFieldMap :
    letI : Nonempty Ψ.cones := ⟨⟨_, h.toFanHom.leastCone_mem hΦ.some.property⟩⟩
    IsIso (h.toFanHom.finiteFanSchemeHom R).functionFieldMap := by
  let hbot := Φ.bot_mem hΦ.some.property
  let hbot' := Ψ.bot_mem (h.toFanHom.leastCone_mem hΦ.some.property)
  let : Nonempty Ψ.cones := ⟨⟨⊥, hbot'⟩⟩
  apply IsIso.of_isIso_fac_right (f := (Φ.affineChartι R ⟨⊥, hbot⟩).functionFieldMap)
    (h := (Ψ.affineChartι R ⟨⊥, hbot'⟩).functionFieldMap)
  rw [← Scheme.Hom.functionFieldMap_comp]
  exact Scheme.Hom.functionFieldMap_congr (h.affineChartι_comp_finiteFanSchemeHom R hbot hbot')

end TauCeti.Toric.Fan.IsSubdivision

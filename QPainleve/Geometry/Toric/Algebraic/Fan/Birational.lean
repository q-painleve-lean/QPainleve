/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.RationalMap.PartialIso.DenseOpen
public import QPainleve.Geometry.Toric.Algebraic.Fan.Subdivision.FunctionField

import QPainleve.AlgebraicGeometry.RationalMap.Composition.Basic
import QPainleve.Geometry.Toric.Algebraic.BaseChange.Subfan

/-!
# Birational changes between toric fans on the same lattice

The common dense torus gives a specified partial isomorphism between the realizations
of two nonempty fans. Its rational map composes by changing the target fan, and for a
subdivision it agrees with the toric projection.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace TauCeti.Toric.Fan

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V}
  (Φ Ψ : Fan i) [Nonempty Φ.cones] [Nonempty Ψ.cones]

local notation "j[" A "]" => Fan.zeroConeChartι R A
local notation "X[" A "]" => Fan.finiteFanScheme R A
local notation "s[" A "]" => Fan.finiteFanSchemeToSpec R A

section RationalMap

variable [IsDomain R] {Φ Ψ}

/-- A toric subdivision realizes the same-lattice birational change by a morphism. -/
@[simp]
theorem IsSubdivision.toRationalMap_finiteFanSchemeHom (h : Φ.IsSubdivision Ψ) :
    (h.toFanHom.finiteFanSchemeHom R).toRationalMap =
      (Scheme.PartialIso.ofDenseOpenImmersions j[Φ] j[Ψ]).toRationalMap := by
  apply Scheme.PartialIso.eq_toRationalMap_of_comp_ofDenseOpenImmersions
  rw [Scheme.RationalMap.comp_toRationalMap, Scheme.Hom.toRationalMap_compHom,
    Φ.zeroConeChartι_def R (Φ.bot_mem (Nonempty.some (α := Φ.cones) inferInstance).property),
    Ψ.zeroConeChartι_def R (Ψ.bot_mem (Nonempty.some (α := Ψ.cones) inferInstance).property),
    h.affineChartι_comp_finiteFanSchemeHom R]

/-- On a common subdivision, postcomposing either projection with the corresponding
toric change gives the other projection. This holds after any dominant morphism
from a preirreducible source to the common subdivision. -/
theorem IsSubdivision.comp_denseTorusPartialIso {Ω : Fan i} [Nonempty Ω.cones]
    (h : Ω.IsSubdivision Φ) (k : Ω.IsSubdivision Ψ) {Z : Scheme.{u}}
    [PreirreducibleSpace Z] (g : Z ⟶ X[Ω]) [IsDominant g] :
    (g ≫ h.toFanHom.finiteFanSchemeHom R).toRationalMap.comp
        (Scheme.PartialIso.ofDenseOpenImmersions j[Φ] j[Ψ]).toRationalMap =
      (g ≫ k.toFanHom.finiteFanSchemeHom R).toRationalMap := by
  calc
    _ = g.toRationalMap.comp
        ((h.toFanHom.finiteFanSchemeHom R).toRationalMap.comp
          (Scheme.PartialIso.ofDenseOpenImmersions j[Φ] j[Ψ]).toRationalMap) := by
      rw [← Scheme.RationalMap.comp_assoc]
      simp only [Scheme.RationalMap.comp_toRationalMap, Scheme.Hom.toRationalMap_compHom]
    _ = g.toRationalMap.comp (Scheme.PartialIso.ofDenseOpenImmersions j[Ω] j[Ψ]).toRationalMap := by
      simp only [h.toRationalMap_finiteFanSchemeHom R,
        Scheme.PartialIso.ofDenseOpenImmersions_toRationalMap_comp]
    _ = _ := by
      rw [← k.toRationalMap_finiteFanSchemeHom R, Scheme.RationalMap.comp_toRationalMap,
        Scheme.Hom.toRationalMap_compHom]

end RationalMap

/-- The partial map of the toric change is defined over the coefficient ring. -/
instance : (Scheme.PartialIso.ofDenseOpenImmersions j[Φ] j[Ψ]).toPartialMap.IsOver s[Φ] s[Ψ] :=
  ⟨Scheme.PartialIso.ofDenseOpenImmersions_isOver j[Φ] j[Ψ] (by
    rw [Φ.zeroConeChartι_finiteFanSchemeToSpec R, Ψ.zeroConeChartι_finiteFanSchemeToSpec R])⟩

end TauCeti.Toric.Fan

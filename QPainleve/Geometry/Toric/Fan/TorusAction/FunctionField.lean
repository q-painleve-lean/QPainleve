/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.BaseChange.Translation
public import QPainleve.Geometry.Toric.Fan.FunctionField

import QPainleve.Geometry.Toric.BaseChange.Fan.Map

/-!
# Torus translation under the comparison of fan schemes

The comparison identifies rational characters and their translation formulas,
including the weighted characters appearing in fixed-center evaluations.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Multiplicative

namespace TauCeti.Toric.Fan

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i) [Nonempty Φ.cones]

local notation "E" => Fan.finiteFanSchemeComplexIso Φ
local notation "Chars" => (Multiplicative (N →+ ℤ) →* ℂˣ)
local notation "C" => algebraMap ℂ (Scheme.functionField (Fan.algebraicRealization Φ))
local notation "t" χ:arg => (Iso.symm E ≪≫ Fan.torusTranslationIso ℂ Φ χ ≪≫ E)

instance isOver_conjugate_torusTranslation_hom (χ : Chars) :
    (t χ).hom.IsOver (Spec (.of ℂ)) :=
  inferInstanceAs ((Iso.inv E ≫ (Φ.torusTranslationIso ℂ χ).hom ≫ Iso.hom E).IsOver _)

/-- The comparison of function fields carries the translation formula for each
rational character to its corresponding character. -/
theorem functionFieldMap_conjugate_torusTranslation_character (χ : Chars)
    (m : Multiplicative (N →+ ℤ)) :
    (t χ).hom.functionFieldMap (Φ.character m) = C (χ m : ℂ) * Φ.character m := by
  obtain ⟨a, rfl⟩ : ∃ a : N →+ ℤ, ofAdd a = m := ⟨m.toAdd, ofAdd_toAdd m⟩
  let f := (Φ.torusTranslationIso ℂ χ).hom
  change ((E).inv ≫ f ≫ (E).hom).functionFieldMap (Φ.character (ofAdd a)) = _
  rw [Scheme.Hom.functionFieldMap_comp, Scheme.Hom.functionFieldMap_comp,
    CommRingCat.comp_apply, CommRingCat.comp_apply,
    Φ.functionFieldMap_finiteFanSchemeComplexIso_character a,
    Φ.functionFieldMap_torusTranslationIso_character ℂ χ a,
    map_mul, Scheme.Hom.functionFieldMap_algebraMap ℂ,
    Φ.functionFieldMap_finiteFanSchemeComplexIso_inv_character a]

/-- Pullback carries the weighted rational character to the original parameter
when the new parameter is divided by the translating character value. -/
theorem functionFieldMap_conjugate_torusTranslation_mul_character (χ : Chars)
    (m : Multiplicative (N →+ ℤ)) (c : ℂˣ) :
    (t χ).hom.functionFieldMap (C (↑(c / χ m) : ℂ) * Φ.character m) =
      C (c : ℂ) * Φ.character m := by
  rw [map_mul, Scheme.Hom.functionFieldMap_algebraMap ℂ,
    Φ.functionFieldMap_conjugate_torusTranslation_character, ← _root_.mul_assoc,
    ← map_mul, ← Units.val_mul, div_mul_cancel]

end TauCeti.Toric.Fan

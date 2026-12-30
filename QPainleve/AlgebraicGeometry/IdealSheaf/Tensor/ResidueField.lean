/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.LineBundle
public import TauCeti.AlgebraicGeometry.Modules.Skyscraper
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-! # Restriction of line bundles to residue points -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData) (L : InvertibleSheaf X)

/-- A line restricted to a reduced one-point subscheme gives the residue-field
skyscraper. No trivialization or rationality of the point is required. -/
theorem nonempty_iso_tensor_pushforwardSubscheme_skyscraperResidueField
    [Subsingleton I.subscheme] [IsReduced I.subscheme] (p : I.subscheme) :
    Nonempty (L.obj ⊗ I.pushforwardSubscheme ≅ skyscraperResidueField (I.subschemeι p)) := by
  obtain ⟨e⟩ := I.nonempty_iso_tensor_pushforwardSubscheme_of_pullback_eq_one L
    (Subsingleton.elim _ _)
  obtain ⟨a⟩ := I.subschemeι.nonempty_pushforward_unit_iso_skyscraperResidueField_of_subsingleton p
  exact ⟨e ≪≫ a⟩

end AlgebraicGeometry.Scheme.IdealSheafData

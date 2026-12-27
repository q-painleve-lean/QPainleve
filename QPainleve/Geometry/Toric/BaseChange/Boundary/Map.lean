/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.BaseChange.Boundary.Basic

import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-!
# Coefficient change on the toric boundary

The toric boundary is obtained by base change both along the ambient closed
immersion and over the coefficient schemes.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.Toric.Fan

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} (S : Type u) [CommRing S] [Algebra R S]

local notation "boundary" => Φ.boundaryIdealSheaf R

/-- The coefficient change morphism restricted to the scheme-theoretic toric boundary. -/
def boundaryMap : (Φ.boundaryIdealSheaf S).subscheme ⟶ (boundary).subscheme :=
  subschemeMap _ _ (Φ.finiteFanSchemeMap R S)
    (le_map_iff_comap_le.mpr (Φ.comap_finiteFanSchemeMap_boundaryIdealSheaf R S).le)

/-- On the boundary the coefficient change morphism lies over the one on the toric model. -/
@[reassoc (attr := simp)]
theorem boundaryMap_subschemeι :
    boundaryMap R (Φ := Φ) S ≫ (boundary).subschemeι =
      (Φ.boundaryIdealSheaf S).subschemeι ≫ Φ.finiteFanSchemeMap R S :=
  subschemeMap_subschemeι _ _ _ _

/-- Changing the coefficient ring to itself induces the identity on the boundary. -/
@[simp]
theorem boundaryMap_self :
    boundaryMap R (Φ := Φ) R = 𝟙 (boundary).subscheme := by
  apply (cancel_mono (boundary).subschemeι).mp
  simp

/-- Two successive coefficient ring changes induce the composite boundary map. -/
@[reassoc (attr := simp)]
theorem boundaryMap_comp_boundaryMap (D : Type u) [CommRing D] [Algebra R D] [Algebra S D]
    [IsScalarTower R S D] :
    boundaryMap S (Φ := Φ) D ≫ boundaryMap R S = boundaryMap R D := by
  apply (cancel_mono (boundary).subschemeι).mp
  simp [finiteFanSchemeMap_comp_finiteFanSchemeMap]

/-- The square along the closed immersion of the toric boundary is cartesian. -/
theorem isPullback_boundaryMap :
    IsPullback (Φ.boundaryIdealSheaf S).subschemeι (boundaryMap R (Φ := Φ) S)
      (Φ.finiteFanSchemeMap R S) (boundary).subschemeι := by
  apply isPullback_of_isClosedImmersion _ _ _ _ (boundaryMap_subschemeι R S).symm
  simp

/-- The boundary family over the new ring is the pullback of the original
boundary along the map of coefficient schemes. -/
theorem isPullback_boundaryMap_toSpec :
    IsPullback (boundaryMap R (Φ := Φ) S)
      ((Φ.boundaryIdealSheaf S).subscheme ↘ Spec (.of S))
      ((boundary).subscheme ↘ Spec (.of R)) (Spec.algebraMap R S) := by
  rw [(boundary).over_eq_subschemeι_comp,
    (Φ.boundaryIdealSheaf S).over_eq_subschemeι_comp]
  exact (isPullback_boundaryMap R S).flip.paste_vert (Φ.isPullback_finiteFanSchemeMap R S)

/-- The coefficient-change morphism of the boundary lies over the base morphism. -/
@[reassoc]
theorem boundaryMap_comp_toSpec :
    boundaryMap R (Φ := Φ) S ≫ ((boundary).subscheme ↘ Spec (.of R)) =
      ((Φ.boundaryIdealSheaf S).subscheme ↘ Spec (.of S)) ≫ Spec.algebraMap R S :=
  (isPullback_boundaryMap_toSpec R S (Φ := Φ)).w

end TauCeti.Toric.Fan
